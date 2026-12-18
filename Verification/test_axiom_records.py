"""Regression checks for complete transitive-axiom audit records."""
import unittest
from axiom_records import parse_axiom_audit


class AxiomAuditRecords(unittest.TestCase):
    def test_multiline_and_prime_name(self):
        raw = "'LeanSF.long_name' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'LeanSF.f\'' does not depend on any axioms\n"
        records = parse_axiom_audit(raw, {'LeanSF.long_name', "LeanSF.f'"})
        self.assertEqual(len(records), 2)
        self.assertIn('[propext, Classical.choice, Quot.sound]', records[0])

    def test_unknown_axiom_on_continuation(self):
        with self.assertRaises(AssertionError):
            parse_axiom_audit("'LeanSF.f' depends on axioms: [propext,\n sorryAx]\n", {'LeanSF.f'})

    def test_incomplete_list(self):
        with self.assertRaises(AssertionError):
            parse_axiom_audit("'LeanSF.f' depends on axioms: [propext,\n", {'LeanSF.f'})

    def test_duplicate_and_missing(self):
        raw = "'LeanSF.f' does not depend on any axioms\n"
        with self.assertRaises(AssertionError):
            parse_axiom_audit(raw + raw, {'LeanSF.f'})
        with self.assertRaises(AssertionError):
            parse_axiom_audit(raw, {'LeanSF.f', 'LeanSF.g'})

    def test_unparsed_output_and_bad_list(self):
        for raw in ["unexpected\n'LeanSF.f' does not depend on any axioms\n",
                    "'LeanSF.f' depends on axioms: [propext,]\n",
                    "'LeanSF.f' does not depend on any axioms\ntrailing garbage"]:
            with self.subTest(raw=raw), self.assertRaises(AssertionError):
                parse_axiom_audit(raw, {'LeanSF.f'})

    def test_empty_axiom_list(self):
        self.assertEqual(parse_axiom_audit("'LeanSF.f' depends on axioms: []\n", {'LeanSF.f'}),
                         ["'LeanSF.f' depends on axioms: []"])


if __name__ == '__main__':
    unittest.main()
