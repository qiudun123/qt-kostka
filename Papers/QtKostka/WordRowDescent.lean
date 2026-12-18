module

public import Papers.QtKostka.WordRowCoefficients

/-!
# The descending output row

The off-diagonal coefficient in a descending output row is one.
When two letters are later identified this formula becomes scalar
multiplication by t, just as in a weakly increasing row.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {R : Type*} [CommRing R] {w : ContentWords n α} {i : Fin (n-1)}

/-- The output row of a strict descent. -/
theorem wordGenerator_at_gt (t : R) (h : w.val (largeLetter i) < w.val (smallLetter i))
    (f : WordModule R n α) :
    wordGenerator α t i f w = (t - 1) * f w + f (wordStep i w) := by
  have e : (LinearMap.proj w).comp (wordGenerator α t i) =
      (t-1) • (LinearMap.proj w : WordModule R n α →ₗ[R] R) + LinearMap.proj (wordStep i w) := by
    apply (wordBasis R n α).ext
    intro v
    change wordGenerator α t i (wordBasis R n α v) w =
      (t-1) * wordBasis R n α v w + wordBasis R n α v (wordStep i w)
    have hn := wordStep_ne h.ne'
    by_cases he : w = v
    · subst v
      rw [wordGenerator_fall t h, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        wordBasis_apply _ (wordStep i w) w, wordBasis_apply _ w (wordStep i w),
        ite_eq_right hn.symm, ite_eq_right hn, smul_zero, smul_eq_mul]
    by_cases hs : wordStep i w = v
    · subst v
      rw [wordGenerator_rise t (show (wordStep i w).val (smallLetter i) <
        (wordStep i w).val (largeLetter i) by rwa [wordStep_large, wordStep_small]),
        wordStep_twice, wordBasis_apply, wordBasis_apply, wordBasis_apply,
        ite_eq_right he, ite_eq_left rfl, ite_eq_left rfl, mul_zero, zero_add]
    rw [wordGenerator_away t he hs, wordBasis_apply, wordBasis_apply,
      ite_eq_right he, ite_eq_right hs, mul_zero, zero_add]
  exact DFunLike.congr_fun e f

/-- A vector constant at the two exchanged words is multiplied there by t. -/
theorem wordGenerator_at_const (t : R) (f : WordModule R n α) (h : f (wordStep i w) = f w) :
    wordGenerator α t i f w = t * f w := by
  rcases le_or_gt (w.val (smallLetter i)) (w.val (largeLetter i)) with hl | hl
  · rw [wordGenerator_at_le t hl, h]
  rw [wordGenerator_at_gt t hl, h, sub_mul, one_mul, sub_add_cancel]

end LeanSF.QtKostka
