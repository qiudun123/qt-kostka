"""Read every multiline Lean type in declaration order and fail closed on unexpected output."""
import re

def parse_types(raw, names):
    text = raw.decode('utf-8')
    assert not any(m in text for m in ['...', '[truncated]', 'Term omitted', '⋯', '…'])
    assert not re.search(r'\b(?:warning|error):', text, re.I)
    heads = []
    # A closed type beginning with a let can be printed as "have x := ...;"
    # followed by unindented lines. Keep the exact bytes in the enclosing
    # block. Accept only the observed continuation syntax after a semicolon.
    continuation = re.compile(r'(?:have [^ \n]+ := [^\n]+;|Eq\.\{[^\n}]+\}(?: [^\n]*)?|∃ \([^\n]+\),)')
    for head in re.finditer(r'^@?([^\s:@]+?)(?=\.\{|\s|:)', text, re.M):
        start = head.start()
        if heads and text[start-2:start] == ';\n':
            end = text.find('\n', start)
            line = text[start:end if end >= 0 else len(text)]
            if continuation.fullmatch(line):
                assert re.search(r'(?: : |^ *)have [^ \n]+ :=[ \n]', text[heads[-1].start():start], re.M)
                continue
        heads.append(head)
    assert len(heads) == len(names), (len(heads), len(names))
    assert text[:heads[0].start()].strip() == ''
    blocks = {}
    for i, (head, name) in enumerate(zip(heads, names, strict=True)):
        assert head[1] == name, (i, head[1], name)
        end = heads[i+1].start() if i+1 < len(heads) else len(text)
        block = text[head.start():end].rstrip()
        assert re.search(r'\s:\s', block), (i, name, block[:90])
        blocks[name] = block
    assert len(blocks) == len(names)
    return blocks

def test_parse_types():
    first = 'LeanSF.A : have x :=\n  F;\nhave y := G;\nEq.{1} x y'
    second = '@LeanSF.B.{u} : have z := R;\n∃ (h : P z),\n  Q h'
    raw = (first + '\n' + second + '\n').encode()
    names = ['LeanSF.A', 'LeanSF.B']
    assert parse_types(raw, names) == dict(zip(names, [first, second]))
    for bad in [raw + raw, raw.replace(b'@LeanSF.B', b'@LeanSF.C'),
                raw.replace(b'Eq.{1}', b'Unknown.{1}'), first.encode(),
                raw.replace(b'Eq.{1}', b'Eq.{1} ...'), raw + b'warning: bad\n']:
        try:
            parse_types(bad, names)
        except AssertionError:
            continue
        raise AssertionError('Malformed type output was accepted')


if __name__ == '__main__':
    test_parse_types()
    print('Type-reader regression tests passed')
