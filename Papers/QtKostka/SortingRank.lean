module

public import Papers.QtKostka.DualImage

/-!
# Rank and the two output spaces

Transporting the dual of the sorting map through the word and sign
pairings leaves its rank unchanged. Thus the rank is the dimension
difference and counts the new last positions at the indicated degree.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Module
open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {d s : ℤ}

/-- Transport by two linear equivalences preserves the rank of the dual map. -/
theorem transported_dual_rank {K V W A B : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [Module.Finite K V] [Module.Finite K W] (f : V →ₗ[K] W)
    (e : A ≃ₗ[K] Dual K W) (u : Dual K V ≃ₗ[K] B) :
    finrank K (LinearMap.range (u.toLinearMap.comp (f.dualMap.comp e.toLinearMap))) =
      finrank K (LinearMap.range f) := by
  rw [LinearMap.range_comp, LinearEquiv.finrank_map_eq,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
    LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- The additive form of the first equality of (78). -/
theorem sortingRank_add (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) (β : Fin l → ℕ) (r : List (Fin (n-1)))
    (hs : s = (n.choose 2 : ℤ) - d) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    finrank (ColorField n) (LinearMap.range (sortingMap α β (tau n) (firstGraded μ D d) r)) +
      finrank (ColorField n) (lowerSpace μ D α s) =
      finrank (ColorField n) (outputSpace μ D α β r s) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have h := finrank_outputClass μ D α β r s
  dsimp only at h
  rw [← dualSorting_range μ D hα β r hs, dualSorting, transported_dual_rank] at h
  exact h

/-- Dimension difference and the rank of the original map, at complementary degrees. -/
theorem sortingRank_difference (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) (β : Fin l → ℕ) (r : List (Fin (n-1)))
    (hs : s = (n.choose 2 : ℤ) - d) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    finrank (ColorField n) (outputSpace μ D α β r s) - finrank (ColorField n) (lowerSpace μ D α s) =
      finrank (ColorField n) (LinearMap.range (sortingMap α β (tau n) (firstGraded μ D d) r)) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  rw [← sortingRank_add μ D hα β r hs, Nat.add_sub_cancel]

/-- The rank is also the count of last positions in E at exactly degree d. -/
theorem sortingRank_count (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) (β : Fin l → ℕ) (r : List (Fin (n-1)))
    (hs : s = (n.choose 2 : ℤ) - d) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    ((outputLast μ D α β r s).filter (fun w =>
      (fillingDegree μ w.val.val : ℤ) = d)).card =
      finrank (ColorField n) (LinearMap.range (sortingMap α β (tau n) (firstGraded μ D d) r)) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have h := card_outputLast_sdiff μ D α β r s
  dsimp only at h
  rw [outputLast_sdiff μ D hα, show (n.choose 2 : ℤ) - s = d by omega,
    sortingRank_difference μ D hα β r hs] at h
  exact h

end LeanSF.QtKostka
