module

public import Papers.QtKostka.CutEquivalence

/-!
# Successive differences without a height bound

Recover a weakly increasing sequence by summing its differences
from zero. A prescribed strict rise constrains only the corresponding
difference. All statements include the empty sequence.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalWords FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {A : Finset (Fin (n-1))} {r : ℕ}

/-- The first difference is measured from zero. -/
def stepSize (v : Fin n → ℕ) (j : Fin n) : ℕ :=
  if 0 < j.val then v j - v ⟨j.val - 1, by omega⟩ else v j

/-- Integrate the differences up to and including the current position. -/
def stepSum (g : Fin n → ℕ) (j : Fin n) : ℕ := ∑ i ∈ Finset.Iic j, g i

/-- Expansion at the first position. -/
theorem stepSum_zero (g : Fin n → ℕ) (h : 0 < n) :
    stepSum g ⟨0,h⟩ = g ⟨0,h⟩ := by
  have he : Finset.Iic (⟨0,h⟩ : Fin n) = {⟨0,h⟩} := by
    ext j
    simp [Fin.le_def, Fin.ext_iff]
  rw [stepSum, he, Finset.sum_singleton]

/-- A new difference adds one summand. -/
theorem stepSum_next (g : Fin n → ℕ) (j : Fin (n-1)) :
    stepSum g (right j) = stepSum g (left j) + g (right j) := by
  have he : Finset.Iic (right j) = insert (right j) (Finset.Iic (left j)) := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, left, right]
    omega
  have hn : right j ∉ Finset.Iic (left j) := by
    rw [Finset.mem_Iic]
    exact (left_lt_right j).not_ge
  rw [stepSum, he, Finset.sum_insert hn, add_comm, stepSum]

/-- Internal differences involve consecutive entries in the original word. -/
theorem stepSize_next (v : Fin n → ℕ) (j : Fin (n-1)) :
    stepSize v (right j) = v (right j) - v (left j) := by
  simp [stepSize, right, left]

/-- The cumulative sums have the requested rises exactly for independent positive steps there. -/
theorem stepSum_ordinary (g : Fin n → ℕ) :
    IsOrdinary A (stepSum g) ↔ ∀ j ∈ A, 0 < g (right j) := by
  rw [isOrdinary_iff_adjacent]
  simp only [stepSum_next, Nat.le_add_right, Nat.lt_add_right_iff_pos, true_and]

/-- A weakly increasing sequence is the cumulative sum of its differences. -/
theorem stepSum_stepSize {v : Fin n → ℕ} (hv : Monotone v) : stepSum (stepSize v) = v := by
  funext ⟨i,hi⟩
  induction i with
  | zero =>
    rw [stepSum_zero]
    simp [stepSize]
  | succ i ih =>
    let j : Fin (n-1) := ⟨i, by omega⟩
    have he : stepSum (stepSize v) (left j) = v (left j) := ih (by omega)
    change stepSum (stepSize v) (right j) = v (right j)
    rw [stepSum_next, he, stepSize_next, Nat.add_sub_of_le (hv (left_lt_right j).le)]

/-- Taking differences is a left inverse on unrestricted nonnegative steps. -/
theorem stepSize_stepSum (g : Fin n → ℕ) : stepSize (stepSum g) = g := by
  funext ⟨i,hi⟩
  cases i with
  | zero => simp [stepSize, stepSum_zero]
  | succ i =>
    let j : Fin (n-1) := ⟨i, by omega⟩
    change stepSize (stepSum g) (right j) = g (right j)
    rw [stepSize_next, stepSum_next, Nat.add_sub_cancel_left]

end LeanSF.QtKostka
