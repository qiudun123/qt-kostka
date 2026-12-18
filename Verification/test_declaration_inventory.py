import unittest

from generate_audit import inventory


class InventoryTests(unittest.TestCase):
    def names(self, code):
        return [d['name'] for d in inventory(code, 'Example.lean')]

    def test_named_section_is_not_a_namespace(self):
        self.assertEqual(self.names('namespace LeanSF\nsection Module\ndef f := 1\nend Module\nend LeanSF'), ['LeanSF.f'])

    def test_dotted_names_are_complete(self):
        self.assertEqual(self.names('namespace LeanSF\ntheorem Coeff.mul : True := by trivial\nend LeanSF'), ['LeanSF.Coeff.mul'])

    def test_namespace_and_anonymous_section(self):
        self.assertEqual(self.names('namespace LeanSF.Test\nsection\n@[simp] theorem f : True := by trivial\nend\nend LeanSF.Test'), ['LeanSF.Test.f'])

    def test_unclosed_scope_is_rejected(self):
        with self.assertRaises(AssertionError):
            self.names('namespace LeanSF\nsection Module\ndef f := 1\nend Module')

    def test_structure_constructor_and_fields(self):
        self.assertEqual(self.names('namespace LeanSF\nstructure Area (n : Nat) where\n  depth : Fin n -> Nat\n  first : True\nnamespace Area\ndef empty := 0\nend Area\nend LeanSF'),
                         ['LeanSF.Area', 'LeanSF.Area.mk', 'LeanSF.Area.depth', 'LeanSF.Area.first', 'LeanSF.Area.empty'])

    def test_structure_extends_is_rejected(self):
        with self.assertRaises(AssertionError):
            self.names('namespace LeanSF\nstructure Uncovered extends Parent where\nend LeanSF')

    def test_structure_deriving_is_rejected(self):
        with self.assertRaises(AssertionError):
            self.names('namespace LeanSF\nstructure Uncovered where\n  value : Nat\n  deriving DecidableEq\nend LeanSF')

    def test_unsupported_declaration_is_rejected(self):
        with self.assertRaises(AssertionError):
            self.names('namespace LeanSF\nclass Uncovered where\nend LeanSF')

    def test_recursive_equations_are_one_named_definition(self):
        code = ('namespace LeanSF\nnoncomputable def valley : Nat -> Nat\n'
                '  | 0 => 1\n  | n + 1 => valley n\n'
                '@[simp] theorem valley_zero : valley 0 = 1 := by rfl\nend LeanSF')
        declarations = inventory(code, 'Example.lean')
        self.assertEqual([(d['name'], d['kind']) for d in declarations],
                         [('LeanSF.valley', 'def'), ('LeanSF.valley_zero', 'theorem')])

    def test_equiv_value_fields_are_not_structure_projections(self):
        code = ('namespace LeanSF\ndef split : Nat ≃ Nat where\n'
                '  toFun := id\n  invFun := id\n'
                '  left_inv := by intro n; rfl\n  right_inv := by intro n; rfl\n'
                'end LeanSF')
        self.assertEqual(self.names(code), ['LeanSF.split'])


    def test_module_prose_is_not_a_declaration(self):
        self.assertEqual(self.names('/-!\ntheorem is explained here.\nnamespace LeanSF\ndef fake := 0\nend LeanSF\n-/\nnamespace LeanSF\ndef real := 1\nend LeanSF'), ['LeanSF.real'])

    def test_nested_comments_keep_real_line_numbers(self):
        code = '/- outer /- inner -/\nnamespace Fake\n-/\nnamespace LeanSF\ndef real := 1\nend LeanSF'
        self.assertEqual(inventory(code, 'Example.lean')[0]['line'], 5)

    def test_string_content_is_not_a_scope(self):
        self.assertEqual(self.names('namespace LeanSF\ndef message := "\nnamespace Fake\n"\nend LeanSF'), ['LeanSF.message'])



    def test_quote_character_does_not_hide_declarations(self):
        code = "namespace LeanSF\ndef quote1 : Char := '\"'\ndef hidden : Nat := 37\ndef quote2 : Char := '\"'\nend LeanSF"
        self.assertEqual(self.names(code), ['LeanSF.quote1', 'LeanSF.hidden', 'LeanSF.quote2'])

if __name__ == '__main__':
    unittest.main()
