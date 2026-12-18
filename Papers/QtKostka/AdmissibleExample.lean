module

public import Papers.QtKostka.BlockCount
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Example 2.5

For the composition (2,1,1) we compute the three label intervals and
the exact restrictions on an arbitrary exponent, then use the general
product formula to compute the cardinality.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

/-- The content in the example. -/
def content211 : Fin 3 → ℕ := ![2, 1, 1]

/-- Its total size is four. -/
theorem content211_total : IsWeakComposition 4 content211 := by
  unfold IsWeakComposition
  decide

/-- The example states necessary and sufficient inequalities on arbitrary digits. -/
theorem admissible211_iff (e : Fin 4 → ℕ) :
    IsAdmissible content211 e ↔
      e 0 ≤ e 1 ∧ e 1 ≤ 2 ∧ e 2 ≤ 1 ∧ e 3 = 0 := by
  have h₀ : labelBlock 4 content211 0 = {0, 1} := by decide
  have h₁ : labelBlock 4 content211 1 = {2} := by decide
  have h₂ : labelBlock 4 content211 2 = {3} := by decide
  have b₀ : 4 - blockEnd content211 0 = 2 := by decide
  have b₁ : 4 - blockEnd content211 1 = 1 := by decide
  have b₂ : 4 - blockEnd content211 2 = 0 := by decide
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [h₀, b₀] at h0
    rw [h₁, b₁] at h1
    rw [h₂, b₂] at h2
    exact ⟨h0.1 (show (0 : Fin 4) ∈ _ from by simp) (show (1 : Fin 4) ∈ _ from by simp)
      (by decide), h0.2 _ (by simp), h1.2 _ (by simp), Nat.eq_zero_of_le_zero (h2.2 _ (by simp))⟩
  · rintro ⟨h, he, hf, hg⟩ a
    fin_cases a
    · change MonotoneOn e (↑(labelBlock 4 content211 0) : Set (Fin 4)) ∧
        ∀ i ∈ labelBlock 4 content211 0, e i ≤ 4 - blockEnd content211 0
      rw [h₀, b₀]
      constructor
      · intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | exact le_rfl | exact h | omega
      · simp [he, h.trans he]
    · simp [h₁, b₁, hf]
    · simp [h₂, b₂, hg]

/-- The two nontrivial factors are four choose two and two choose one. -/
theorem card_admissible211 :
    Fintype.card (Admissible 4 content211) = (4 : ℕ).choose 2 * 2 ∧
    Fintype.card (Admissible 4 content211) = 12 := by
  rw [card_admissible_prod content211_total]
  decide

end LeanSF.QtKostka
