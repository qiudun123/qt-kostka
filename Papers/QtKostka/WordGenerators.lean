module

public import Papers.QtKostka.WordSteps

/-!
# The three branches of the permutation module action

Words index an honest basis over the coefficient ring. We define the
generators by their values on this basis, using the position move of
the preceding section. Equal adjacent letters carry the scalar t.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ} {R V W : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Local rule on the vector for a word and the vector for its neighbor. -/
def wordRule (t : R) (a b : Fin k) (x y : V) : V :=
  if a < b then y else if a = b then t • x else (t-1) • x + t • y

/-- The ascending branch has no diagonal term. -/
theorem wordRule_lt (t : R) {a b : Fin k} (h : a < b) (x y : V) :
    wordRule t a b x y = y := ite_eq_left h

/-- Equal entries just scale the current vector. -/
theorem wordRule_eq (t : R) (a : Fin k) (x y : V) :
    wordRule t a a x y = t • x := by
  rw [wordRule, ite_eq_right (lt_irrefl a), ite_eq_left rfl]

/-- The descending branch of (63). -/
theorem wordRule_gt (t : R) {a b : Fin k} (h : b < a) (x y : V) :
    wordRule t a b x y = (t-1) • x + t • y := by
  rw [wordRule, ite_eq_right h.not_gt, ite_eq_right h.ne']

/-- Any linear map acts termwise on the local rule. -/
theorem map_wordRule (t : R) (a b : Fin k) (x y : V) (f : V →ₗ[R] W) :
    f (wordRule t a b x y) = wordRule t a b (f x) (f y) := by
  rw [wordRule, wordRule]
  split_ifs <;> simp only [map_add, map_smul]

/-- The ambient module spanned by words of content α. -/
abbrev WordModule (R : Type*) (n : ℕ) (α : Fin k → ℕ) := ContentWords n α → R

/-- The basis of the permutation module indexed by all words of the given content. -/
noncomputable def wordBasis (R : Type*) [CommRing R] (n : ℕ) (α : Fin k → ℕ) :
    Module.Basis (ContentWords n α) R (WordModule R n α) :=
  Pi.basisFun R _

/-- Linear extension of the three-branch rule on any pair of positions. -/
noncomputable def wordMove (α : Fin k → ℕ) (t : R) (i j : Fin n) :
    Module.End R (WordModule R n α) :=
  (wordBasis R n α).constr R fun w => wordRule t (w.val i) (w.val j)
    (wordBasis R n α w) (wordBasis R n α (positionMove i j w))

/-- Basis formula for a position pair. -/
theorem wordMove_basis (t : R) (i j : Fin n) (w : ContentWords n α) :
    wordMove α t i j (wordBasis R n α w) = wordRule t (w.val i) (w.val j)
      (wordBasis R n α w) (wordBasis R n α (positionMove i j w)) := by
  rw [wordMove, Module.Basis.constr_basis]

/-- The simple generators acting on words of content α. -/
noncomputable def wordGenerator (α : Fin k → ℕ) (t : R) (i : Fin (n-1)) :
    Module.End R (WordModule R n α) :=
  wordMove α t (smallLetter i) (largeLetter i)

/-- Equation (63) for the indicated simple generator. -/
theorem wordGenerator_basis (t : R) (i : Fin (n-1)) (w : ContentWords n α) :
    wordGenerator α t i (wordBasis R n α w) =
      wordRule t (w.val (smallLetter i)) (w.val (largeLetter i))
        (wordBasis R n α w) (wordBasis R n α (wordStep i w)) :=
  wordMove_basis t _ _ w

end LeanSF.QtKostka
