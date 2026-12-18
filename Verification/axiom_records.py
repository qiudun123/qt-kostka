"""Parse every complete Lean axiom record; reject truncation and unparsed output."""
import re

ALLOWED_AXIOMS = frozenset({'propext', 'Classical.choice', 'Quot.sound'})
RECORD = re.compile(
    r"^'(?P<name>[^\r\n]+)' (?:depends on axioms:\s*\[(?P<axioms>[^\]]*)\]"
    r"|(?P<none>does not depend on any axioms))[ \t]*(?:\r?\n|$)", re.MULTILINE)


def parse_axiom_audit(raw, expected_names):
    records = []
    names = set()
    position = 0
    for match in RECORD.finditer(raw):
        assert not raw[position:match.start()].strip(), 'Unparsed or incomplete axiom audit output'
        name = match['name']
        assert name not in names, 'Duplicate axiom record: ' + name
        names.add(name)
        if match['axioms'] is not None:
            text = match['axioms'].strip()
            axioms = [a.strip() for a in text.split(',')] if text else []
            assert all(axioms) and len(set(axioms)) == len(axioms), 'Malformed axiom list: ' + name
            assert set(axioms) <= ALLOWED_AXIOMS, (name, axioms)
            record = f"'{name}' depends on axioms: [{', '.join(axioms)}]"
        else:
            record = f"'{name}' does not depend on any axioms"
        records.append(record)
        position = match.end()
    assert not raw[position:].strip(), 'Unparsed or incomplete axiom audit suffix'
    assert names == set(expected_names), {'missing': sorted(set(expected_names) - names),
                                         'unexpected': sorted(names - set(expected_names))}
    return records
