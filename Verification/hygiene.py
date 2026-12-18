"""Fail closed on unexpected proof sources, proof shortcuts, holes or target changes."""
from pathlib import Path
import hashlib
import json
import re
from generate_audit import inventory, check as check_inventory
from lean_source import mask_comments
from indices import generate as check_map

ROOT=Path(__file__).resolve().parents[1]
BANNED=re.compile(
    r"\b(sorry|sorryAx|admit|axiom|unsafe|opaque|native_decide|implemented_by|extern|"
    r"run_tac|run_cmd|elab|macro|syntax|partial|nonrec|unseal|declare_syntax_cat|"
    r"maxHeartbeats|skipKernelTC|proofAsSorry)\b|^\s*set_option\b|^\s*#",
    flags=re.M)
IMPORT=re.compile(r'^(?:(?:public|private|meta) )*import (?:all )?(\S+)\s*$',re.M)
HEADER=re.compile(r'^theorem (\S+)\s+(.+?) := by\n',re.M|re.S)
CHALLENGE='comparator/Challenge.lean'
SOLUTION='comparator/Solution.lean'
DEFS='QtKostka/ChallengeDefs.lean'
NAMES=["powers_exist","substitutions_exist","modified_exists_unique","column_exists_unique","hhl_identity","odd_formula","positivity","deletion_exact","ranks_valid","tableau_bijection","tableau_formula","refined_schur","printed_branch"]


def no_holes(code,label):
    match=BANNED.search(code)
    assert not match,(label, match[0] if match else None)


def challenge_checks(spec,proof,defs,cfg):
    assert spec.startswith(defs+'\n'), 'The specification text has changed'
    imports=IMPORT.findall(spec)
    assert imports and all(name.startswith('Mathlib.') for name in imports)
    assert IMPORT.findall(proof)==['QtKostka.Bridge']
    left,right=HEADER.findall(spec[len(defs):]),HEADER.findall(proof)
    assert len(left)==len(right)==13 and [n for n,_ in left]==NAMES
    assert left==right,'The public statements differ'
    assert cfg==dict(challenge_module='Challenge',solution_module='Solution',
                     theorem_names=['QtKostka.Challenge.'+n for n in NAMES], definition_names=[],
                     permitted_axioms=['propext','Classical.choice','Quot.sound'])
    code=mask_comments(spec)
    holes=re.findall(r'^  sorry$',code,re.M)
    assert len(holes)==len(left)
    no_holes(re.sub(r'^  sorry$','',code,flags=re.M),CHALLENGE)
    no_holes(mask_comments(proof),SOLUTION)


def check_graph(modules):
    active=set()
    done=set()
    def visit(node):
        if node in done:
            return
        assert node in modules and node not in active, node
        active.add(node)
        for child in modules[node]:
            if child.startswith(('Lean.','Mathlib.','Std.','Batteries.','Aesop.','Qq.')):
                continue
            assert child in modules,(node,child)
            if node.startswith('SymmetricFunctions.'):
                assert child.startswith('SymmetricFunctions.'),(node,child)
            if node.startswith('Papers.'):
                assert child.startswith(('Papers.QtKostka.','SymmetricFunctions.Core.',
                                         'SymmetricFunctions.Models.')),(node,child)
            if node=='QtKostka.ChallengeDefs':
                raise AssertionError('A local definition reached the independent specification')
            visit(child)
        active.remove(node)
        done.add(node)
    visit('Solution')
    assert done==modules.keys(),('Unreachable proof source',modules.keys()-done)


def regression(spec,proof,defs,cfg,graph):
    def fails(f,*args):
        try:
            f(*args)
        except AssertionError:
            return
        raise AssertionError('A negative control was accepted')
    for bad in ['axiom a : True','noncomputable opaque q : Nat','theorem x : True := by admit',
                'example : True := by native_decide','set_option maxHeartbeats 900000',
                'unsafe def f := 1','@[implemented_by aux] def q := 1','#eval 0']:
        fails(no_holes,bad,'negative')
    fails(challenge_checks,spec,proof,defs,cfg|{'definition_names':['QtKostka.Challenge.q']})
    fails(challenge_checks,spec.replace('X 0','X 1',1),proof,defs,cfg)
    fails(challenge_checks,spec,proof.replace('∃! P','∃ P',1),defs,cfg)
    fails(challenge_checks,spec,proof,defs,cfg|{'permitted_axioms':cfg['permitted_axioms']+['sorryAx']})
    fails(check_graph,graph|{'Solution':['Challenge']})
    fails(check_graph,graph|{'Hidden':[]})
    fails(check_graph,graph|{'Papers.QtKostka.Main':['Solution']})
    fails(check_graph,graph|{'QtKostka.ChallengeDefs':['Papers.QtKostka.Main']})
    print('16 hygiene negative controls passed')


def check():
    manifest=check_inventory()
    check_map()
    read=lambda f:(ROOT/f).read_text(encoding='utf-8')
    proof_files={r['path'] for r in manifest['source_files']}
    cfg=json.loads(read('comparator.json'))
    spec,proof,defs=map(read,[CHALLENGE,SOLUTION,DEFS])
    challenge_checks(spec,proof,defs,cfg)
    modules={}
    for path in sorted(proof_files):
        code=mask_comments(read(path))
        no_holes(code,path)
        name='Solution' if path==SOLUTION else path[:-5].replace('/','.')
        imports=IMPORT.findall(code)
        assert len(imports)==len(re.findall(r'^(?:(?:public|private|meta) )*import\b',code,re.M)),path
        assert name not in modules
        modules[name]=imports
    check_graph(modules)
    regression(spec,proof,defs,cfg,modules)
    other={'Examples/PublicAPI.lean','Examples/ReadResults.lean','Verification/Graph.lean',
           'Verification/QtKostkaBaseline.lean','Verification/PacketGuard.lean',
           'audit/AllDeclarations.lean','audit/Types.lean'}
    import os
    found=set()
    for base,dirs,files in os.walk(ROOT):
        if Path(base)==ROOT:
            dirs[:]=[d for d in dirs if d not in ('.git','.lake','.verification')]
        found.update((Path(base)/f).relative_to(ROOT).as_posix() for f in files if f.endswith('.lean'))
    assert found==proof_files|other|{CHALLENGE},found^(proof_files|other|{CHALLENGE})
    for f in other:
        clean=mask_comments(read(f))
        assert not re.search(r'\b(?:sorry|sorryAx|axiom|admit|native_decide|unsafe|implemented_by|extern)\b',clean),f
        assert 'Challenge' not in IMPORT.findall(clean)
        if f.startswith('Examples/'):
            assert not inventory(read(f),f)
            no_holes(clean,f)
    assert sum(len(re.findall(r'^example\b',read(f),re.M)) for f in other if f.startswith('Examples/'))==20
    assert all(k.startswith(('SymmetricFunctions.Core.','SymmetricFunctions.Models.'))
               for k in IMPORT.findall(read('Examples/PublicAPI.lean')))
    rows=json.loads(read('Verification/Targets.json'))['targets']
    assert len(rows)==len({t['theorem'] for t in rows})==38
    assert all(r['state']=='PROVED' and r['paper']=='QtKostka' and
               r['check_file']=='Verification/QtKostkaBaseline.lean' and
               r['module']=='Papers.QtKostka.Main' for r in rows)
    guards=re.findall(r'^#check \((\S+) : (\S+)\)$',read('Verification/QtKostkaBaseline.lean'),re.M)
    assert len(guards)==38 and set(guards)=={(t['theorem'],t['type']) for t in rows}
    vendor={p for p in proof_files if p.startswith(('Papers/','SymmetricFunctions/'))}
    assert len(vendor)==934
    assert read('audit/library.sha256')==''.join(
        hashlib.sha256((ROOT/k).read_bytes()).hexdigest()+'  '+k+'\n' for k in sorted(vendor))
    print('Source, import, statement, placeholder and inventory checks passed')
    return manifest


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    check()
