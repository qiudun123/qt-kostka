"""Generate a source-anchored audit of every named core and paper declaration.

Supported current source shape: namespace scopes, named or anonymous sections,
named definitions/theorems/instances, dotted declaration names, and simple
structures with their constructors and all explicitly named projections. Reject new
declaration shapes until their inventory support is implemented explicitly.
Lean checks the actual transitive axioms of the generated complete name list.
"""
from pathlib import Path
import hashlib
import json
import re
from lean_source import mask_comments

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:noncomputable\s+)?"
    r"(abbrev|def|theorem|lemma|instance)\s+"
    r"(?:\(priority\s*:=\s*\d+\)\s+)?"
    r"([\w\u0080-\uffff']+(?:\.[\w\u0080-\uffff']+)*)"
)


def inventory(text, path):
    scopes = []
    found = []
    current_structure = None
    for number, line in enumerate(mask_comments(text).splitlines(), 1):
        if line.strip() and not line.startswith(' '):
            current_structure = None
        if current_structure and re.match(r'^  [\w\u0080-\uffff\x27]+\s*:', line):
            field = line.strip().split(':', 1)[0].strip()
            found.append({'name': current_structure + '.' + field, 'kind': 'projection',
                          'source': path, 'line': number})
        assert not (current_structure and line.strip().startswith('deriving ')), (
            'Derived structure instances need explicit inventory support', path, number)
        if line.startswith('structure '):
            assert line.rstrip().endswith('where') and ' extends ' not in line, (
                'Only simple one-line structure headers are covered', path, number)
            name = '.'.join([name for kind, name in scopes if kind == 'namespace'] + [line.split()[1]])
            assert name.startswith(('LeanSF.', 'QtKostka.'))
            found.extend([
                {'name': name, 'kind': 'structure', 'source': path, 'line': number},
                {'name': name + '.mk', 'kind': 'constructor', 'source': path, 'line': number},
            ])
            current_structure = name
        if line.startswith('namespace '):
            scopes.append(('namespace', line.split()[1]))
        elif line == 'noncomputable section':
            scopes.append(('section', None))
        elif line == 'section' or line.startswith('section '):
            scopes.append(('section', line.split()[1] if len(line.split()) > 1 else None))
        elif line == 'end' or line.startswith('end '):
            assert scopes, ('Unexpected scope end', path, number)
            kind, name = scopes.pop()
            if line != 'end':
                assert name == line.split()[1], ('Mismatched scope', path, number, kind, name)
        m = DECL.match(line)
        if re.match(r'^(?:noncomputable\s+)?instance\b', line):
            assert m, ('Anonymous instances are not covered by this audit', path, number)
        assert not re.match(r'^(?:@\[[^\]]*\]\s*)*(?:private\s+)?(?:class|opaque|axiom)\s', line), (
            'Unsupported declaration shape', path, number)
        if m:
            namespace = [name for kind, name in scopes if kind == 'namespace']
            name = '.'.join(namespace + [m.group(2)])
            assert name.startswith(('LeanSF.', 'QtKostka.')), (name, path, number)
            found.append({'name': name, 'kind': m.group(1), 'source': path, 'line': number})
    assert not scopes, ('Unclosed source scopes', path, scopes)
    assert len({d['name'] for d in found}) == len(found), ('Duplicate names in source', path)
    return found


ROOT = Path(__file__).resolve().parents[1]
HEAD = """import Solution
set_option pp.all false
set_option pp.explicit false
set_option pp.fullNames true
set_option pp.universes true
set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
"""


def source_inventory():
    paths = [p for d in ('SymmetricFunctions', 'Papers', 'QtKostka')
             for p in (ROOT / d).rglob('*.lean')] + [ROOT / 'comparator/Solution.lean']
    files, decls = [], []
    for path in sorted(paths):
        src = path.relative_to(ROOT).as_posix()
        content = path.read_bytes()
        assert not content.startswith(b'\xef\xbb\xbf') and b'\r' not in content, src
        files.append(dict(path=src, sha256=hashlib.sha256(content).hexdigest()))
        decls.extend(inventory(content.decode('utf-8'), src))
    assert len({d['name'] for d in decls}) == len(decls)
    return dict(inventory_format='complete_named_sources_v3', source_files=files, declarations=decls)


def artifacts(manifest):
    names = [d['name'] for d in manifest['declarations']]
    return {'Verification/Declarations.json': json.dumps(manifest, ensure_ascii=False, indent=2)+'\n',
            'audit/Types.lean': HEAD + ''.join('#check @'+n+'\n' for n in names),
            'audit/AllDeclarations.lean': 'import Solution\n'+''.join('#print axioms '+n+'\n' for n in names)}


def check(write=False):
    manifest = source_inventory()
    for key, text in artifacts(manifest).items():
        if write:
            (ROOT/key).write_bytes(text.encode())
        else:
            assert (ROOT/key).read_bytes() == text.encode(), 'Regenerate '+key
    print(len(manifest['source_files']), 'proof and definition sources,',
          len(manifest['declarations']), 'named declarations including instances and projections')
    return manifest


if __name__ == '__main__':
    import argparse
    if not __debug__:
        raise SystemExit('Assertions must be enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--write', action='store_true', help='refresh the checked-in inventory and audits')
    check(parser.parse_args().write)
