module

public import Papers.QtKostka.PaddedContent

/-!
# Statistics on the enlarged alphabet

All pairwise comparisons are preserved. Hence the ranks, the degree,
the descent set and semistandardness agree on the two alphabets.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ}

/-- Padding does not change the standardization, including the prescribed tie rule. -/
theorem standardize_padWord (h : PaddedContent lam α) (w : OutputWord lam) :
    standardize ((padWord h) w).val = standardize w.val := by
  apply standardWord_ext
  intro i j
  rw [standardize_lt, standardize_lt]
  exact or_congr Iff.rfl (and_congr (Fin.castLE_injective h.1).eq_iff Iff.rfl)

/-- The tiebreaker on words is therefore unchanged. -/
theorem descents_padWord (h : PaddedContent lam α) (μ : Nat.Partition n) (w : OutputWord lam) :
    descents μ ((padWord h) w).val = descents μ w.val := by
  rw [← descents_standardize, standardize_padWord, descents_standardize]

/-- The degree agrees before and after padding. -/
theorem degree_padWord (h : PaddedContent lam α) (μ : Nat.Partition n) (w : OutputWord lam) :
    fillingDegree μ ((padWord h) w).val = fillingDegree μ w.val := by
  rw [← fillingDegree_standardize, standardize_padWord, fillingDegree_standardize]

/-- The extension restricts to the actual SSYT sets of every shape. -/
def padTableau (h : PaddedContent lam α) (μ : Nat.Partition n) :
    SSYT μ (partitionRow lam) ≃ SSYT μ α :=
  (padWord h).subtypeEquiv (fun _ => Iff.rfl)

/-- The unique semistandard tableau in the first matching still occurs just once. -/
theorem paddedTableau_card (h : PaddedContent lam α) :
    Fintype.card (SSYT lam α) = 1 :=
  (Fintype.card_congr (padTableau h lam).symm).trans (kostkaCount_self lam)

end LeanSF.QtKostka
