module

public import Papers.QtKostka.OddPosition

/-!
# Endpoint tests for the last positions

Expose the two tails at consecutive indices and the independence of
the choice of color for the preceding rows.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {D : Finset (Fin n)} {d s : ℤ}

/-- For any pair of lines, precedence before the first color is independent of color. -/
theorem rowBefore_all_colors (μ : Nat.Partition n) (r t : TableLine lam) (c c' : Color n) :
    RowBefore μ (r,c) (t,zeroColor n) ↔ RowBefore μ (r,c') (t,zeroColor n) := by
  rw [rowBefore_zero, rowBefore_zero]

/-- Both tail identities, including the passage from zero to negative one at degree zero. -/
theorem lowerLast_consecutive {k : ℕ} {α : Fin k → ℕ}
    (hα : IsWeakComposition n α) (hs : s = (n.choose 2 : ℤ) - d)
    (w : ContentFiber μ α D) :
    (w ∈ lowerLast μ D α s ↔ d < (fillingDegree μ w.val.val : ℤ)) ∧
    (w ∈ lowerLast μ D α (s+1) ↔ d ≤ (fillingDegree μ w.val.val : ℤ)) := by
  rw [mem_lowerLast hα,mem_lowerLast hα]
  omega


end LeanSF.QtKostka
