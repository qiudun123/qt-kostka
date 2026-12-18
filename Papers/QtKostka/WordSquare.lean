module

public import Papers.QtKostka.WordGenerators
import Mathlib.Tactic.Module

/-!
# Quadratic and distant relations on words

The identities are proved on arbitrary vectors first, then evaluated on
the words and their actual neighbors. Neither the ring characteristic
nor the choice of parameter is restricted at this step.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Two applications on a word and its neighbor. -/
theorem wordRule_square (t : R) (a b : Fin k) (x y : V) :
    wordRule t a b (wordRule t a b x y) (wordRule t b a y x) =
      (t-1) • wordRule t a b x y + t • x := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [wordRule_lt t h, wordRule_gt t h]
  · simp only [wordRule_eq]
    module
  · simp only [wordRule_lt t h, wordRule_gt t h]

/-- The independent local rules on a rectangle of four inputs commute. -/
theorem wordRule_commute (t : R) (a b c d : Fin k) (x y z u : V) :
    wordRule t a b (wordRule t c d x y) (wordRule t c d z u) =
      wordRule t c d (wordRule t a b x z) (wordRule t a b y u) := by
  unfold wordRule
  split_ifs <;> module

/-- Quadratic relation as equality of the two actual endomorphisms. -/
theorem wordMove_square (α : Fin k → ℕ) (t : R) (i j : Fin n) :
    wordMove α t i j * wordMove α t i j =
      (t-1) • wordMove α t i j + algebraMap R _ t := by
  apply (wordBasis R n α).ext
  intro w
  rw [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
    wordMove_basis, map_wordRule, wordMove_basis, wordMove_basis, positionMove_twice,
    positionMove_apply, positionMove_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact wordRule_square t _ _ _ _

/-- The distant generator relation for disjoint position pairs. -/
theorem wordMove_commute (α : Fin k → ℕ) (t : R) {i j a b : Fin n}
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    wordMove α t i j * wordMove α t a b = wordMove α t a b * wordMove α t i j := by
  apply (wordBasis R n α).ext
  intro w
  simp only [Module.End.mul_apply, wordMove_basis, map_wordRule, positionMove_apply,
    Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hja hjb,
    Equiv.swap_apply_of_ne_of_ne hia.symm hja.symm,
    Equiv.swap_apply_of_ne_of_ne hib.symm hjb.symm, positionMove_commute hia hib hja hjb]
  exact wordRule_commute t _ _ _ _ _ _ _ _

end LeanSF.QtKostka
