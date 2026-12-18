module

public import Papers.QtKostka.TableauSimple

/-!
# Coefficients of the permutation module action

Reading an output coordinate in the word basis gives the transpose
of the three-branch input rule. This form of the formulas applies to
the pullback that forgets the distinctions between equal letters.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {R : Type*} [CommRing R] {w : ContentWords n α} {i : Fin (n-1)}

/-- Coefficients of a word basis vector. -/
theorem wordBasis_apply (R : Type*) [CommRing R] (w v : ContentWords n α) :
    wordBasis R n α w v = if v = w then 1 else 0 := by
  simp [wordBasis, Pi.basisFun_apply, Pi.single_apply]

/-- Moving a position changes the word when the entries are different. -/
theorem wordStep_ne (h : w.val (smallLetter i) ≠ w.val (largeLetter i)) :
    wordStep i w ≠ w := by
  intro he
  exact h (by rw [← wordStep_small i w, he])

/-- An output coordinate off the adjacent pair vanishes. -/
theorem wordGenerator_away (t : R) {v : ContentWords n α} (h : w ≠ v)
    (hs : wordStep i w ≠ v) : wordGenerator α t i (wordBasis R n α v) w = 0 := by
  have hn : w ≠ wordStep i v := fun e => hs (by rw [e, wordStep_twice])
  rw [wordGenerator_basis, wordRule]
  split_ifs <;> simp only [Pi.smul_apply, Pi.add_apply, wordBasis_apply, ite_eq_right h,
    ite_eq_right hn, smul_zero, add_zero]

/-- The output row of a weakly increasing pair. -/
theorem wordGenerator_at_le (t : R) (h : w.val (smallLetter i) ≤ w.val (largeLetter i))
    (f : WordModule R n α) : wordGenerator α t i f w = t * f (wordStep i w) := by
  have e : (LinearMap.proj w).comp (wordGenerator α t i) =
      t • (LinearMap.proj (wordStep i w) : WordModule R n α →ₗ[R] R) := by
    apply (wordBasis R n α).ext
    intro v
    change wordGenerator α t i (wordBasis R n α v) w = t * wordBasis R n α v (wordStep i w)
    by_cases he : w = v
    · subst v
      rcases h.eq_or_lt with he | hl
      · rw [wordGenerator_equal t he, wordStep_equal he, Pi.smul_apply, smul_eq_mul]
      rw [wordGenerator_rise t hl, wordBasis_apply, wordBasis_apply,
        ite_eq_right (wordStep_ne hl.ne).symm, ite_eq_right (wordStep_ne hl.ne), mul_zero]
    by_cases hs : wordStep i w = v
    · subst v
      have hl := h.lt_of_ne fun e => he (wordStep_equal e).symm
      rw [wordGenerator_fall t (show (wordStep i w).val (largeLetter i) <
        (wordStep i w).val (smallLetter i) by rwa [wordStep_large, wordStep_small]),
        wordStep_twice, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, wordBasis_apply,
        wordBasis_apply, wordBasis_apply, ite_eq_right he, ite_eq_left rfl, ite_eq_left rfl,
        smul_zero, zero_add, smul_eq_mul]
    rw [wordGenerator_away t he hs, wordBasis_apply, ite_eq_right hs, mul_zero]
  exact DFunLike.congr_fun e f

end LeanSF.QtKostka
