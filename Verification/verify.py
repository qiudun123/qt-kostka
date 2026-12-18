#!/usr/bin/env python3
"""Clean package audit for the standalone repository and its source archives."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import subprocess
import sys
import time

from axiom_records import parse_axiom_audit, ALLOWED_AXIOMS
from type_records import parse_types, test_parse_types
from hygiene import check as hygiene

ROOT=Path(__file__).resolve().parents[1]
HIDDEN={'.lake','.verification','.git','__pycache__'}


def sha(p):
    h=hashlib.sha256()
    with Path(p).open('rb') as f:
        for block in iter(lambda:f.read(1048576),b''):
            h.update(block)
    return h.hexdigest()


def snapshot():
    result={}
    for path,dirs,files in os.walk(ROOT,followlinks=False):
        base=Path(path)
        if base==ROOT:
            dirs[:]=[x for x in dirs if x not in HIDDEN]
        dirs[:]=[x for x in dirs if x!='__pycache__']
        for x in dirs+files:
            assert not (base/x).is_symlink(),base/x
        for x in files:
            if x=='.git' and base==ROOT:
                continue
            f=base/x
            assert f.is_file()
            result[f.relative_to(ROOT).as_posix()]=sha(f)
    return dict(sorted(result.items()))


def clean_head():
    if not (ROOT/'.git').exists():
        return 'SOURCE_ARCHIVE'
    def git(*args):
        return subprocess.check_output(['git',*args],cwd=ROOT,text=True).strip()
    assert not git('status','--porcelain'),'Dirty working tree'
    return git('rev-parse','HEAD')


def write(path,value):
    path.write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n',encoding='utf-8')


def inspect_graph(path,manifest,records):
    data=[json.loads(line) for line in path.read_text(encoding='utf-8').splitlines()]
    size=data.pop()
    graph={r['name']:r for r in data}
    assert size=={'entries':len(data)} and len(graph)==len(data)
    assert all(r['kind'] in {'theorem','def'} and set(r['axioms'])<=ALLOWED_AXIOMS for r in data)
    for r in data:
        refs=set(r['references'])
        assert len(refs)==len(r['references']) and set(r['type'])-{r['name']}<=refs
        for n in refs:
            if n.startswith(('LeanSF.','QtKostka.')):
                assert n in graph,n
            if n in graph:
                assert set(graph[n]['axioms'])<=set(r['axioms']),(n,r['name'])
        if r['module']=='QtKostka.ChallengeDefs':
            assert not any(x.startswith(('LeanSF.','_private.QtKostka.')) for x in refs),r['name']
    names=[r['name'] for r in manifest['declarations']]
    assert len(names)==len(records)
    expected={r['path'].removesuffix('.lean').replace('/','.') for r in manifest['source_files']}
    expected.remove('comparator.Solution')
    expected.add('Solution')
    assert {v['module'] for v in data}<=expected
    for a,log in zip(manifest['declarations'],records):
        row=graph[a['name']]
        mod=a['source'].removesuffix('.lean').replace('/','.')
        assert row['module']==('Solution' if mod=='comparator.Solution' else mod)
        assert log.startswith("'"+a['name']+"' ")
        assert row['kind']=='theorem' if a['kind'] in ('theorem','lemma') else (
            row['kind']=='def' or a['kind']=='instance')
        used=set(log.split('[',1)[1][:-1].split(', ')) if '[' in log else set()
        assert used==set(row['axioms']),a['name']
    return dict(constants=len(data),theorem_bodies=sum(graph[n]['kind']=='theorem' for n in names),
                definitions=sum(graph[n]['kind']=='def' for n in names),graph_sha256=sha(path))


def verify(clean=True):
    tick=time.monotonic()
    os.chdir(ROOT)
    run=Path('.verification')/datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
    assert not run.parent.is_symlink()
    run.mkdir(parents=True)
    rec=dict(format='qt_kostka_audit_v1',run=run.as_posix(),status='RUNNING',
             clean_build=clean,commands=[],warnings=0)
    def save():
        rec['seconds']=round(time.monotonic()-tick,2)
        write(run/'ACCEPTANCE.json',rec)
        if clean:
            write(run.parent/'ACCEPTANCE.json',rec)
    def step(name,args,filename=None):
        start=time.monotonic()
        path=run/(filename or (name+'.log'))
        print(name,flush=True)
        with path.open('xb') as log:
            status=subprocess.run(args,stdout=log,stderr=subprocess.STDOUT,cwd=ROOT).returncode
        text=path.read_text(encoding='utf-8')
        rec['commands'].append(dict(label=name,exit_code=status,seconds=round(time.monotonic()-start,2),
                                    file=path.name,sha256=sha(path)))
        rec['warnings']+=len(re.findall(r'\bwarning:',text,re.I))
        save()
        if status or rec['warnings'] or re.search(r'\berror:',text,re.I):
            raise RuntimeError('See '+str(path)+'\n'+text[-1200:])
        return text
    try:
        rec['git_commit']=clean_head()
        rec['inputs']=snapshot()
        assert (ROOT/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.35.0'
        assert (ROOT/'.lake/build').resolve().is_relative_to(ROOT)
        lean=step('version',['lake','env','lean','--version']).strip()
        assert 'version 4.35.0' in lean
        rec['lean']=lean
        packages=json.loads((ROOT/'lake-manifest.json').read_bytes())['packages']
        assert len(packages)==9
        rec['dependencies']={}
        for dep in packages:
            k=dep['name']
            path=ROOT/'.lake/packages'/k
            assert path.resolve().is_relative_to(ROOT/'.lake/packages')
            actual=subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()
            assert actual==dep['rev'] and re.fullmatch(r'[a-f0-9]{40}',actual)
            assert not subprocess.check_output(['git','-C',str(path),'status','--porcelain','--untracked-files=no'])
            license_text=(path/'LICENSE').read_text()
            assert ('MIT License' if k=='Cli' else 'Apache License') in license_text
            assert actual in (ROOT/'docs/DEPENDENCIES.md').read_text()
            rec['dependencies'][k]=dict(revision=actual,license_sha256=sha(path/'LICENSE'))
        assert rec['dependencies']['mathlib']['revision']=='56a005855ea17e0b0958f73ec801ae140b0a1679'
        for file in ['test_declaration_inventory','test_axiom_records','type_records','hygiene']:
            step(file,[sys.executable,'Verification/'+file+'.py'])
        test_parse_types()
        manifest=hygiene()
        if clean:
            step('clean',['lake','clean','QtKostka'])
            assert not list((ROOT/'.lake/build/lib/lean').rglob('*.olean')), 'Stale local build'
        step('build',['lake','build'])
        lean=['lake','env','lean','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']
        for stem in ['PublicAPI','ReadResults']:
            step(stem,lean+['Examples/'+stem+'.lean'])
        guards=step('Numbered',lean+['Verification/QtKostkaBaseline.lean'])
        targets=json.loads((ROOT/'Verification/Targets.json').read_bytes())['targets']
        for r in targets:
            assert r['theorem'] in guards
        assert all(s not in guards for s in ['...', '⋯', '…', '[truncated]', 'Term omitted'])
        rec['numbered_type_guards']=len(targets)
        rec['consumer_examples']=20
        names=[r['name'] for r in manifest['declarations']]
        raw=step('Axioms',lean+['audit/AllDeclarations.lean'],'AXIOM_AUDIT.log')
        records=parse_axiom_audit(raw,names)
        rec['axiom_format']='complete_multiline_records_v2'
        rec['named_declarations']=len(records)
        rec['source_files']=len(manifest['source_files'])
        rec['audit_sha256']=sha(run/'AXIOM_AUDIT.log')
        step('Types',lean+['audit/Types.lean'])
        types=parse_types((run/'Types.log').read_bytes(),names)
        write(run/'Types.json',types)
        rec['types_sha256']=sha(run/'Types.json')
        step('Graph',lean+['Verification/Graph.lean'],'Graph.jsonl')
        rec.update(inspect_graph(run/'Graph.jsonl',manifest,records))
        step('guard_compile',lean+['Verification/PacketGuard.lean'])
        assert snapshot()==rec['inputs'] and clean_head()==rec['git_commit']
        rec['status']='PASS' if clean else 'DEVELOPMENT_ONLY'
    except BaseException:
        rec['status']='FAIL'
        raise
    finally:
        save()
    print(rec['status'],rec['git_commit'],rec['named_declarations'],rec['seconds'],flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    if len(sys.argv)!=1:
        raise SystemExit('Usage: bash Verification/run.sh')
    verify()
