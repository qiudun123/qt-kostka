"""Generate navigable indices from reviewed records, with canonical Lean names and source links."""
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parents[1]
SECTIONS = dict(zip(['01','02','03','04','05','06','A'],[
    'The two formulas', 'Odd fillings and the refinement', 'Evaluation and orthogonality',
    'Hecke actions, invariants and multiplicities', 'The incidence table and the rank difference',
    'Cocharge, deletion and matching', 'Appendix A. Interpolation and separation']))
KIND = {'lemma','theorem','claim','proposition','corollary'}


def generate(write=False):
    decls = json.loads((ROOT/'Verification/Declarations.json').read_bytes())['declarations']
    defs = {r['name']:r for r in decls}
    m = json.loads((ROOT/'Verification/Manuscript.json').read_bytes())
    targets = json.loads((ROOT/'Verification/Targets.json').read_bytes())['targets']
    ts = {t['id']:t for t in targets}
    env,eqs,claims = m['environments'],m['equations'],m['claims']
    assert (len(ts),len(env),len(eqs),len(claims))==(38,71,108,469)
    assert len({r['id'] for r in claims})==len(claims)
    assert {k['target'] for k in env if 'target' in k}==set(ts)
    assert sum(t['kind'] in KIND for t in env)==39
    assert len({r['number'] for r in env})==71 and len({r['number'] for r in eqs})==108
    assert len(m['context'])==24
    assert all(1<=e['page']<=m['pages'] for e in env+eqs)
    def output(path,lines):
        data=('\n'.join(lines).rstrip()+'\n').encode()
        p=ROOT/'docs'/path
        if write:
            p.parent.mkdir(exist_ok=True,parents=True)
            p.write_bytes(data)
        else:
            assert p.read_bytes()==data,path
    def loc(x):
        return str(x['lines'][0])+' to '+str(x['lines'][1])
    def link(n,depth=1):
        item=defs[n]
        label=n.removeprefix('LeanSF.QtKostka.')
        return '[`'+label+'`]('+'../'*depth+item['source']+'#L'+str(item['line'])+')'
    def linkrow(i):
        # GitHub lowercases heading anchors. Keep the section file and display ID intact.
        return '['+i+'](map/'+i.split('-')[0]+'.md#item-'+i.lower()+')'
    assert linkrow('A-02')=='[A-02](map/A.md#item-a-02)'
    def overlap(x,lo,hi):
        a,b=x['lines']
        return a<=hi and b>=lo
    def aligned(x):
        lo,hi=x.get('lines',[x.get('line')]*2)
        return [r for r in claims if overlap(r,lo,hi)]
    def claimlinks(e):
        records=aligned(e)
        assert records and [r['id'] for r in records]==e['claims'],e
        return ', '.join(map(linkrow,e['claims']))
    def numbering(e):
        return e['kind'].capitalize()+' '+e['number']
    direct={n for r in claims for n in r['declarations']}
    assert len(direct)==1585 and direct<=set(defs)
    assert m['revision']=='qtkostka3' and m['pages']==43
    assert m['sha256']==dict(tex='9c1e7a53ed0c49801c7f68d1ac09eb0e3b33d38c8957b38333df924527a3258a')
    assert [e['number'] for e in eqs]==[str(k) for k in range(1,101)]+['A.'+str(k) for k in range(1,9)]
    assert len({e['label'] for e in eqs})==108
    assert all(len(set(r['declarations']))==len(r['declarations']) for r in claims)
    assert all(r['kind'] not in ('refutation','correction') for r in claims)
    assert sum(e['kind']=='definition' for e in env)==24 and sum(e['kind']=='example' for e in env)==8
    assert sum(len(e.get('items',[])) for e in env)==54
    assert {e['number'] for e in env if e['kind']=='claim'}=={'3.9.1','5.4.1'}
    for e in env:
        for j,item in enumerate(e.get('items',[]),1):
            assert item['index']==j and e['lines'][0]<=item['line']<=e['lines'][1]
            last=e['items'][j]['line']-1 if j<len(e['items']) else e['lines'][1]
            assert item['lines']==[item['line'],last]
            assert item['claims'] and item['claims']==[r['id'] for r in aligned(item)]
    for line,name in [(995,'hook_forced_last'),(1400,'equalExponentsSum'),(2552,'blockSort_strict_iff'),(2610,'sortedQuotient_basis'),
                      (2740,'sortingClaim'),(3490,'upperTerms_polynomial'),(3749,'singleRow_unique'),
                      (4755,'earlierConstruction')]:
        assert any(overlap(r,line,line) and 'LeanSF.QtKostka.'+name in r['declarations'] for r in claims)
    assert sum(len(r['declarations']) for r in claims)==2302
    index=['# Manuscript index','',
         'Numbers and inclusive line ranges follow the supplied `qtkostka3.tex`, including Appendix A.',
         'Page references use a local typesetting of this file without author blocks. For other layouts',
         'use the result and equation numbers. The source manuscript is outside this repository.','',
         'The [worked example](SEMANTICS.md#the-hook-example) gives 25. The two exchanges',
         'with a forced integer have different final pairs and hence different choices.','',
         '## Section maps','',
         'Each row points to one or more definitions and proofs. The 469 rows include proof steps,',
         'conditions, unnumbered claims and example calculations. A row is a reading unit and can',
         'use several declarations. The [reading conventions](SEMANTICS.md) explain parameter ranges,',
         'index translations, normalizations and exceptional cases.','']
    for sec,title in SECTIONS.items():
        rows=[c for c in claims if c['section']==sec]
        index.append(f'- [{title}](map/{sec}.md) ({len(rows)} rows)')
        lines=['# '+title,'','[Index](../MANUSCRIPT.md) · [Conventions](../SEMANTICS.md) · [Proof guide](../PROOF.md)','',
               'Identifiers without a namespace prefix are in `LeanSF.QtKostka`. Each name links to the',
               'declaration. Consequences can require all the listed results together.','']
        for x in rows:
            abbrev=x['id']
            assert x['lines'][0]<=x['lines'][1] and x['declarations'] and x['statement']
            where=[numbering(t) for t in env if overlap(x,*t['lines'])]
            where+=['('+e['number']+')' for e in eqs if overlap(x,e['line'],e['line'])]
            lines += ['## Item '+abbrev,'',f"Lines {loc(x)} · {x['kind'].upper()}"+
                      (' · '+', '.join(where) if where else ''),'',x['statement'],'',
                      ' · '.join(link(n,2) for n in x['declarations']),'']
        output('map/'+sec+'.md',lines)
    index+=['','## Statements and proof claims','',
            'Theorems 1.10 and 6.3 have one proof. The 39 occurrences below have 38 distinct',
            'guarded types. Open the type alias for the main statement and the detail links for component results.','',
            '| Result | Page | Lines | Theorem and exact type | Detail |',
            '|---|---:|---|---|---|']
    for e in env:
        if e['kind'] not in KIND:
            continue
        t=ts[e['target']]
        assert t['theorem'] in {n for r in aligned(e) for n in r['declarations']}
        assert t['theorem'] in defs and t['type'] in defs
        index.append(f"| {numbering(e)} | {e['page']} | {loc(e)} | {link(t['theorem'])} · {link(t['type'])} | {claimlinks(e)} |")
    index+=['','## Enumerated items','',
            'The links follow each numbered list within a result. In Lemma A.4 the three items',
            'define the comparison used in the statement.','',
            '| Result | Item | Lines | Detail |','|---|---:|---:|---|']
    for e in env:
        for item in e.get('items',[]):
            index.append(f"| {numbering(e)} | {item['index']} | {loc(item)} | {claimlinks(item)} |")
    index+=['','## Definitions and examples','',
            '| Item | Page | Lines | Detail |','|---|---:|---|---|']
    for e in env:
        if e['kind'] not in KIND:
            index.append(f"| {numbering(e)} | {e['page']} | {loc(e)} | {claimlinks(e)} |")
    index+=['','## Numbered equations','',
            '| Equation | Page | Label line | Detail |','|---|---:|---:|---|']
    for e in eqs:
        index.append(f"| ({e['number']}) | {e['page']} | {e['line']} | {claimlinks(e)} |")
    index+=['','## Literature and mathematical inputs','',
            'Historical attributions and references to alternate methods are distinguished from',
            'assertions used in the argument. The source does not define all the constructions',
            'mentioned in its survey. No historical attribution is a premise in Lean.','',
            '| Lines | Role | Scope |','|---|---|---|']
    for x in m['context']:
        index.append(f"| {loc(x)} | {x['kind']} | {x['note']} |")
    index+=['','## Reproduction','',
            'The [machine-readable map](../Verification/Manuscript.json) also pins the SHA-256 digest of the TeX file.',
            'The [declaration manifest](../Verification/Declarations.json) gives full names, source lines',
            'and file hashes. [Verification](VERIFICATION.md) regenerates every type, direct dependency',
            'and transitive axiom record.']
    output('MANUSCRIPT.md',index)
    print('Checked 39 result occurrences, 54 list items, 24 definitions, 8 examples, 108 equations, 469 claim groups')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    generate(p.parse_args().write)
