#!/usr/bin/env python3
"""Sandboxed named export and replay for all local declarations, including each proof body."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
import resource
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
KERNELS = ['Lean default', 'Lean paranoid', 'lean4lean', 'nanoda', 'con-leche', 'con-ron']
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']
# The built-in comparison targets from Lake 4.35, including the quotient primitive.
PRIMITIVES = """Quot Quot.mk Quot.lift Quot.ind
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor
Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
optParam autoParam semiOutParam outParam""".split()


def sha(file):
    with Path(file).open('rb') as f:
        h = hashlib.sha256()
        for block in iter(lambda: f.read(1048576), b''):
            h.update(block)
    return h.hexdigest()


def save_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False)+'\n', encoding='utf-8')


def command(*args):
    return subprocess.check_output(args, text=True, cwd=ROOT).strip()


def sandbox(prefix, cmd, env=None, *, writable=False):
    """Retain namespace isolation, mount the compiler and proof files read-only, disallow network."""
    bw = shutil.which('bwrap')
    assert bw, 'A working Linux bubblewrap installation is required'
    flags = [bw, '--ro-bind', '/', '/', '--tmpfs', '/home', '--tmpfs', '/root',
             '--tmpfs', '/run/user', '--tmpfs', '/tmp', '--dir', '/tmp/home', '--dev', '/dev',
             '--proc', '/proc', '--clearenv', '--tmpfs', '/run', '--tmpfs', '/var']
    for path in [ROOT, prefix]:
        flags += ['--ro-bind', str(path), str(path)]
    if writable:
        flags += ['--bind', str(ROOT/'.lake'), str(ROOT/'.lake')]
    for k,v in {'PATH':os.environ['PATH'], **(env or {}), 'LEAN_ABORT_ON_PANIC':'1',
                'HOME':'/tmp/home'}.items():
        flags += ['--setenv', k, v]
    return flags+['--unshare-all', '--die-with-parent', '--new-session', '--chdir',
                  str(ROOT), '--', *map(str,cmd)]


def resolve(prefix):
    raw = subprocess.check_output(sandbox(prefix,[prefix/'bin/lake','env'],writable=True),
                                  cwd=ROOT, env={}, text=True)
    env = dict(line.split('=',1) for line in raw.splitlines() if '=' in line)
    assert env.get('LEAN_PATH') and env.get('PATH')
    return {key:env[key] for key in ('PATH','LEAN_PATH')}


def export(prefix, env, out):
    cfg = json.loads((ROOT/'comparator.json').read_bytes())
    assert cfg['permitted_axioms']==AXIOMS and cfg['definition_names']==[]
    decls = json.loads((ROOT/'Verification/Declarations.json').read_bytes())['declarations']
    names = [x['name'] for x in decls]
    assert set(cfg['theorem_names']) <= set(names)
    assert len(set(names)) == len(names)
    items = {}
    for label, module, roots in [('challenge',cfg['challenge_module'],cfg['theorem_names']),
                                 ('proof',cfg['solution_module'],names)]:
        t = time.monotonic()
        data = out/(label+'.ndjson')
        print('Export', module, len(roots), 'named roots', flush=True)
        args = [prefix/'bin/leanexport',module,'--',*PRIMITIVES,*AXIOMS,*roots]
        with data.open('xb') as target, (out/(label+'-export.log')).open('xb') as log:
            subprocess.run(sandbox(prefix,args,env),stdout=target,stderr=log,
                           cwd=ROOT,env={},check=True)
        assert data.stat().st_size > 0
        items[label]=dict(roots=len(roots),bytes=data.stat().st_size,sha256=sha(data),
                          seconds=round(time.monotonic()-t,2))
        print(label,items[label],flush=True)
    save_json(out/'EXPORT.json',items)
    return items



def kernel_commands(prefix, out, proof, challenge=None):
    """Keep the full input. Nanoda uses its main thread to avoid small fixed worker stacks."""
    tools = prefix/'bin'
    config = out/'nanoda.json'
    save_json(config, dict(use_stdin=False, export_file_path=str(proof), permitted_axioms=AXIOMS,
                           unpermitted_axiom_hard_error=False, num_threads=1,
                           nat_extension=True, string_extension=True))
    first = ([tools/'lake','comparator','--challenge-from-export',challenge,
              '--solution-from-export',proof] if challenge else
             sandbox(prefix,[tools/'leanchecker','--from-export',proof]))
    return [first, sandbox(prefix,[tools/'leanchecker-paranoid','--from-export',proof]),
            sandbox(prefix,[tools/'lean4lean','--import',proof]),
            sandbox(prefix,[tools/'nanoda_bin',config]),
            sandbox(prefix,[tools/'con-leche',proof]), sandbox(prefix,[tools/'con-ron',proof])]


@contextmanager
def stack_for_checkers():
    old, hard = resource.getrlimit(resource.RLIMIT_STACK)
    size = 256*1024*1024
    if old != resource.RLIM_INFINITY and old < size:
        assert hard == resource.RLIM_INFINITY or hard >= size
        resource.setrlimit(resource.RLIMIT_STACK,(size,hard))
    try:
        yield
    finally:
        resource.setrlimit(resource.RLIMIT_STACK,(old,hard))


def check_all(prefix,out,proof,challenge,jobs):
    commands = kernel_commands(prefix,out,proof,challenge)
    def run(i):
        file=out/('kernel-'+str(i+1)+'.log')
        tick=time.monotonic()
        print('Checking',KERNELS[i],flush=True)
        with file.open('xb') as log:
            proc=subprocess.run(commands[i], stdout=log, stderr=subprocess.STDOUT, cwd=ROOT)
        row=dict(kernel=KERNELS[i], code=proc.returncode, seconds=round(time.monotonic()-tick,2),
                 log=file.name, sha256=sha(file))
        print(row,flush=True)
        return row
    with stack_for_checkers(), ThreadPoolExecutor(max_workers=jobs) as pool:
        rows=list(pool.map(run,range(len(commands))))
    save_json(out/'kernels.json',rows)
    return rows


def lists(out,graph):
    cfg=json.loads((ROOT/'comparator.json').read_bytes())
    ds=json.loads((ROOT/'Verification/Declarations.json').read_bytes())['declarations']
    assert all(d['kind'] in {'theorem','lemma','def','abbrev','instance'} for d in ds)
    assert all(graph[d['name']]['kind'] in {'theorem','def'} for d in ds)
    for name, data in [('targets',cfg['theorem_names']),
                       ('theorems',[d['name'] for d in ds if graph[d['name']]['kind']=='theorem']),
                       ('definitions',[d['name'] for d in ds if graph[d['name']]['kind']=='def'])]:
        assert data and len(set(data)) == len(data)
        (out/(name+'.txt')).write_text(''.join(s+'\n' for s in data), encoding='utf-8')



def negative_controls(prefix,env,out,jobs):
    """Identical metadata and types, with exactly one proof term made ill-typed."""
    label = 'LeanSF.QtKostka.colorModulus_eq'
    clean = out/'control-ok'
    bad = out/'control-bad'
    clean.mkdir()
    bad.mkdir()
    base = clean/'small.ndjson'
    changed = bad/'small.ndjson'
    with base.open('xb') as fp:
        subprocess.run(sandbox(prefix,[prefix/'bin/leanexport','Solution','--',*PRIMITIVES,*AXIOMS,
                                       label],env),stdout=fp,check=True,cwd=ROOT,env={})
    names = {0:''}
    count = 0
    with base.open('rb') as src, changed.open('xb') as dst:
        for line in src:
            if line.startswith(b'{"in":') or line.startswith(b'{"thm":'):
                parsed = json.loads(line)
                if 'str' in parsed:
                    part = parsed['str']
                    if part['pre'] in names:
                        names[parsed['in']] = (names[part['pre']]+'.'+part['str']).lstrip('.')
                if 'thm' in parsed and names.get(parsed['thm']['name']) == label:
                    record = parsed['thm']
                    assert record['value'] != record['type']
                    record['value'] = record['type']
                    count += 1
                    line = json.dumps(parsed,separators=(',',':')).encode()+b'\n'
            dst.write(line)
    assert count == 1 and sha(base)!=sha(changed)
    ok = check_all(prefix,clean,base,None,jobs)
    assert all(r['code']==0 for r in ok), 'Valid control failed'
    wrong = check_all(prefix,bad,changed,None,jobs)
    assert all(r['code']!=0 for r in wrong), 'Invalid proof accepted'
    for r in wrong:
        note = (bad/r['log']).read_text(errors='replace')
        if r['kernel']=='lean4lean' and 'invalid environment extension has been accessed' in note:
            r['diagnostic']='aborted in error reporting, no type diagnostic'
        elif r['kernel']=='nanoda':
            assert 'assertion failed' in note and 'def_eq' in note, note[:1000]
            r['diagnostic']='failed definitional equality assertion'
        else:
            assert 'type mismatch' in note.lower() and label in note, note[:1000]
            r['diagnostic']='reported type mismatch'
    # Make the separate parser control explicit. Duplicate the final theorem record.
    last=base.read_bytes().splitlines()[-1]
    assert 'thm' in json.loads(last)
    dup=bad/'duplicate.ndjson'
    dup.write_bytes(base.read_bytes()+last+b'\n')
    repeat=bad/'duplicate.log'
    with repeat.open('xb') as f:
        proc=subprocess.run(sandbox(prefix,[prefix/'bin/lean4lean','--import',dup]),
                            stdout=f,stderr=subprocess.STDOUT,cwd=ROOT)
    assert proc.returncode==1 and 'Duplicate declaration: '+label in repeat.read_text()
    return dict(target=label,duplicate_code=proc.returncode,duplicate_log_sha256=sha(repeat),valid_sha256=sha(base),invalid_sha256=sha(changed),
                valid=ok,invalid=wrong)



def replay(jobs):
    import re
    os.chdir(ROOT)
    assert not os.environ.get('COMPARATOR_BWRAP'), 'Use the installed bubblewrap'
    assert shutil.which('bwrap') and jobs>0
    report=json.loads((ROOT/'.verification/ACCEPTANCE.json').read_bytes())
    commit=report['git_commit']
    assert report['status']=='PASS' and report['warnings']==0
    def stable():
        assert report['inputs']==snapshot()
        if commit!='SOURCE_ARCHIVE':
            assert command('git','rev-parse','HEAD')==commit and not command('git','status','--porcelain')
    stable()
    prefix=Path(command('lean','--print-prefix')).resolve()
    tick=time.monotonic()
    out=ROOT/'.verification'/('replay-'+datetime.now(timezone.utc).strftime('%Y%m%dT%H%M%S%fZ'))
    out.mkdir()
    print('Evidence in',out.relative_to(ROOT),flush=True)
    graph_path=ROOT/report['run']/'Graph.jsonl'
    assert sha(graph_path)==report['graph_sha256']
    graph={r['name']:r for r in map(json.loads,graph_path.read_text().splitlines()) if 'name' in r}
    lists(out,graph)
    env=resolve(prefix)
    # The clean audit intentionally excludes the question holes. Build them here.
    build=out/'challenge-build.log'
    with build.open('xb') as log:
        subprocess.run(sandbox(prefix,[prefix/'bin/lake','build','Challenge'],writable=True),
                       stdout=log,stderr=subprocess.STDOUT,cwd=ROOT,env={},check=True)
    warnings=[l for l in build.read_text().splitlines() if 'warning:' in l]
    assert len(warnings)==13 and all("comparator/Challenge.lean:" in l and
                                     "declaration uses `sorry`" in l for l in warnings),warnings
    items=export(prefix,env,out)
    with (out/'guard.log').open('xb') as log:
        cfile, tool = out/'guard.c',out/'guard'
        for cmd in [[prefix/'bin/lean','-c',cfile,'Verification/PacketGuard.lean'],
                    [prefix/'bin/leanc','-O2','-o',tool,cfile,'-lLake','-lLeanExport'],
                    sandbox(prefix,[tool,out])]:
            subprocess.run(cmd,check=True,stdout=log,stderr=subprocess.STDOUT,cwd=ROOT)
    note=(out/'guard.log').read_text()
    assert note.endswith('GUARD_PASS\n') and note.count('Rejected as required')==4
    assert 'warning:' not in note and 'error:' not in note
    print(note,flush=True)
    controls=negative_controls(prefix,env,out,jobs)
    proof=out/'proof.ndjson'
    challenge=out/'challenge.ndjson'
    rows=check_all(prefix,out,proof,challenge,jobs)
    assert all(row['code']==0 for row in rows)
    assert 'Your solution is okay!' in (out/'kernel-1.log').read_text()
    for k in items:
        assert items[k]['sha256']==sha(out/(k+'.ndjson'))
    stable()
    results=dict(status='PASS', git_commit=commit, acceptance_sha256=sha(ROOT/'.verification/ACCEPTANCE.json'),
                 run=out.relative_to(ROOT).as_posix(),seconds=round(time.monotonic()-tick,2),
                 packets=items,allowed_axioms=AXIOMS, sandbox='bubblewrap', nanoda_threads=1,
                 challenge_build_sha256=sha(build), guard_sha256=sha(out/'guard.log'), controls=controls, kernels=rows,
                 parser_count=int(re.search(r'Parsed (\d+) declarations',note)[1]),
                 tool_sha256={p:sha(prefix/'bin'/p) for p in
                              ('lean','lake','leanexport','leanchecker','leanchecker-paranoid','lean4lean',
                               'nanoda_bin','con-leche','con-ron')})
    save_json(out/'REPLAY.json',results)
    save_json(ROOT/'.verification/REPLAY.json',results)
    print('REPLAY_PASS',items['proof']['sha256'],flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    sys.path.insert(0,str(ROOT/'Verification'))
    from verify import snapshot
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=1,choices=range(1,7))
    replay(parser.parse_args().jobs)
