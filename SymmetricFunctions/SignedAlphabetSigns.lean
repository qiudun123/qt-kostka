module

public import SymmetricFunctions.SignedLetterWeight

/-! Actual Boolean sign choices in the signed alphabet, with target-sign independence and the existing manuscript weight. -/

@[expose] public section

namespace LeanSF.SignedAlphabet

variable {α : Type*}

def ofSign (a : α) (s : Bool) : Letter α := toLex (a, s)

@[simp] theorem ofSign_false (a : α) : ofSign a false = negative a := rfl

@[simp] theorem ofSign_true (a : α) : ofSign a true = positive a := rfl

@[simp] theorem value_ofSign (a : α) (s : Bool) : value (ofSign a s) = a := rfl

@[simp] theorem isNegative_ofSign (a : α) (s : Bool) : IsNegative (ofSign a s) ↔ s = false := Iff.rfl

theorem ofSign_value_sign (c : Letter α) : ofSign (value c) (ofLex c).2 = c := rfl

variable [LinearOrder α]

theorem precedes_ofSign (a b : α) (s t : Bool) :
    Precedes (ofSign a s) (ofSign b t) ↔ a < b ∨ a = b ∧ s = false := Iff.rfl

theorem precedes_target_sign (c : Letter α) (a : α) (s : Bool) :
    Precedes c (ofSign a s) ↔ Precedes c (negative a) := Iff.rfl

omit [LinearOrder α] in
theorem weight_ofSign {R : Type*} [CommRing R] (q : R) (a : α) (s : Bool) :
    weight q (ofSign a s) = if s then MvPolynomial.C q * MvPolynomial.X a else -MvPolynomial.X a := by
  cases s <;> rfl

end LeanSF.SignedAlphabet
