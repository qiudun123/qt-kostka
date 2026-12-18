module

public import Papers.QtKostka.SuccessiveSteps

/-!
# Independent choices of successive differences

The unrestricted height is important in the principal specialization argument.
Reindex the sequences by all independent differences and interchange
two finite sums to obtain their exponents.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalWords FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {A : Finset (Fin (n-1))} {r : ℕ}

/-- The exact independent choices with lower bounds one at the prescribed rises. -/
def independentSteps (n : ℕ) (A : Finset (Fin (n-1))) :
    {v : Fin n → ℕ // IsOrdinary A v} ≃ {g : Fin n → ℕ // ∀ j ∈ A, 0 < g (right j)} where
  toFun v := ⟨stepSize v.val, (stepSum_ordinary _).mp (by
    rw [stepSum_stepSize v.property.1]
    exact v.property)⟩
  invFun g := ⟨stepSum g.val, (stepSum_ordinary _).mpr g.property⟩
  left_inv v := Subtype.ext (stepSum_stepSize v.property.1)
  right_inv g := Subtype.ext (stepSize_stepSum g.val)

/-- Each step contributes once for every position from its index to the end. -/
theorem stepSum_weight (g : Fin n → ℕ) :
    (∑ j, stepSum g j) = ∑ i, (n - i.val) * g i := by
  have he (j : Fin n) : Finset.Iic j = Finset.univ.filter fun i => i ≤ j := by
    ext i
    simp
  simp only [stepSum, he, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hf : (Finset.univ.filter fun j => i ≤ j) = Finset.Ici i := by ext j; simp
  rw [← Finset.sum_filter, hf, Finset.sum_const, Fin.card_Ici, smul_eq_mul]

/-- The exponent identity for the cut sequence expansion. -/
theorem difference_weight {v : Fin n → ℕ} (h : Monotone v) :
    (∑ i, v i) = ∑ i, (n - i.val) * stepSize v i := by
  rw [← stepSum_weight, stepSum_stepSize h]

end LeanSF.QtKostka
