module

public import Papers.QtKostka.ArmBalance
public import Papers.QtKostka.SurvivingSupport

/-!
# The second scaled Schur condition

A row violation forces cancellation. The surviving unsigned words
satisfy the original row condition, so their monomials are dominated
by the diagram before conjugation.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField SignedAlphabet
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ ρ : Nat.Partition n} {k : ℕ} {w : Fin n → Fin k} {u v x : Fin n}

/-- The scalar shift is exactly the second parameter. -/
theorem IsTChoice.weight (h : IsTChoice μ w u) (b : Fin n → Bool) (hb : b u = false) :
    fillingWeight q t μ (tRank w (flipSign u b)) = t * fillingWeight q t μ (tRank w b) := by
  rw [fillingWeight, fillingWeight, h.inversion_eq b hb, h.major_succ b hb, pow_succ]
  ring

/-- Every survivor of the second test has letters at least the row number. -/
theorem t_row_bound (hs : signingSum 1 (tAlphabet k) μ w ≠ 0) (u : Fin n) :
    rowAt μ u ≤ (w u).val := by
  by_contra! he
  obtain ⟨a,ha⟩ := exists_tChoice (μ := μ) (w := w) ⟨u,he⟩
  exact hs (signingSum_cancel a ha.weight)

/-- The t flag with respect to the conjugate diagram. -/
theorem filling_t_flag (μ : Nat.Partition n) :
    ∀ ν, (schurBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 1) n
        (fillingFunction q t μ)) ν ≠ 0 → partitionDominanceLE μ.conjugate ν := by
  let _ : Fintype (Bool ×ₗ Fin n) := Fintype.ofEquiv (Fin n × Bool) (tAlphabet n)
  apply filling_flag 1 (tAlphabet n)
  intro ρ w hw hs
  rw [Nat.Partition.conjugate_conjugate]
  exact row_le_dominance hw (t_row_bound hs)

end LeanSF.QtKostka
