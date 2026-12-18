module

public import Papers.QtKostka.OddTableau

/-!
# The two weights under the odd-word bijection

Record the additive equation for the first exponent before doing
natural-number subtraction. Reindex the exact odd sum with both
indeterminates free.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ}

/-- There is no truncation in the first exponent. -/
theorem tableau_budget (μ : Nat.Partition n) (x : SYT lam) :
    inversion μ (oddTableauEquiv lam μ x).val.val + degreeShift μ (tableauD μ x) = cocharge x ∧
      majorIndex μ (oddTableauEquiv lam μ x).val.val = majorShift μ (tableauD μ x) := by
  obtain ⟨hd,hD⟩ := oddTableauEquiv_stat μ x
  rw [← hD, ← hd]
  exact ⟨inversion_add_shift μ _,rfl⟩

/-- For each tableau the assigned descent set has a shift at most the cocharge. -/
theorem tableau_shift_le (μ : Nat.Partition n) (x : SYT lam) :
    degreeShift μ (tableauD μ x) ≤ cocharge x := by
  rw [← (tableau_budget μ x).1]
  exact Nat.le_add_left _ _

/-- Every assigned set uses only boxes that have a lower neighbor. -/
theorem tableauD_subset (μ : Nat.Partition n) (x : SYT lam) :
    tableauD μ x ⊆ descentDomain μ := by
  rw [← (oddTableauEquiv_stat μ x).2]
  exact (descents_subset _ _).1

/-- Identify the two exponents in the proof of Theorem 1.11. -/
theorem tableau_exponents (μ : Nat.Partition n) (x : SYT lam) :
    inversion μ (oddTableauEquiv lam μ x).val.val = cocharge x - degreeShift μ (tableauD μ x) ∧
      majorIndex μ (oddTableauEquiv lam μ x).val.val = majorShift μ (tableauD μ x) := by
  obtain ⟨hd,hD⟩ := oddTableauEquiv_stat μ x
  rw [← hD, ← hd]
  exact degree_budget μ _

/-- Equality of the right sides of the two formulae for any weights. -/
theorem oddWords_eq_tableaux {R : Type*} [CommSemiring R] (q t : R) (lam μ : Nat.Partition n) :
    (∑ w ∈ oddWords lam μ, q ^ inversion μ w.val * t ^ majorIndex μ w.val) =
      ∑ x : SYT lam, q ^ (cocharge x - degreeShift μ (tableauD μ x)) *
        t ^ majorShift μ (tableauD μ x) := by
  rw [← Finset.sum_coe_sort]
  symm
  apply Fintype.sum_equiv (oddTableauEquiv lam μ)
  intro x
  rw [(tableau_exponents μ x).1, (tableau_exponents μ x).2]

/-- In particular the cardinality is independent of the filling shape. -/
theorem oddWords_card (lam μ : Nat.Partition n) :
    (oddWords lam μ).card = Fintype.card (SYT lam) := by
  rw [Fintype.card_congr (oddTableauEquiv lam μ), Fintype.card_coe]

end LeanSF.QtKostka
