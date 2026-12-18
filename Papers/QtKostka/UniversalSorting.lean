module

public import Papers.QtKostka.SpechtSorting

/-!
# The universal sorting rank

The calculation of the column class on the permutation module fixes
the remaining diagonal rank. Additivity now computes the rank on every
finite-dimensional representation.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke Module
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}

/-- In any Specht decomposition only copies of the given shape contribute. -/
theorem sortingRank_diagonal {m : Nat.Partition n → ℕ}
    {e : V ≃ₗ[ColorField n] SpechtCopies m}
    (he : ∀ p v ν i, e (ρ p v) ν i = spechtAction ν p (e v ν i))
    (lam : Nat.Partition n) :
    finrank (ColorField n) (LinearMap.range (partitionSortingMap lam (tau n)
      (fun i => ρ (generator n (tau n) i)))) =
      m lam * finrank (ColorField n) (LinearMap.range
        (partitionSortingMap lam (tau n) (spechtOperators lam))) := by
  rw [sortingRank_copies (ρ := ρ) (e := e) he lam,
    Finset.sum_eq_single_of_mem lam (Finset.mem_univ _)]
  intro μ _ hne
  rw [sortingRank_off hne, mul_zero]

/-- The permutation module computation gives rank one on the diagonal Specht module. -/
theorem sortingRank_self (lam : Nat.Partition n) :
    finrank (ColorField n) (LinearMap.range
      (partitionSortingMap lam (tau n) (spechtOperators lam))) = 1 := by
  obtain ⟨e,he⟩ := youngRule (rows_total lam)
  have hd := sortingRank_diagonal (e := e) (ρ := inducedAction n (partitionRow lam) (tau n))
    he lam
  rw [kostkaCount_self, one_mul] at hd
  exact hd.symm.trans (rank_partitionSortingMap_permutation lam)

/-- The multiplicity formula using the original sorting list and Hecke action. -/
theorem rank_eq_spechtMultiplicity [Module.Finite (ColorField n) V]
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (lam : Nat.Partition n) :
    finrank (ColorField n) (LinearMap.range (partitionSortingMap lam (tau n)
      (fun i => ρ (generator n (tau n) i)))) = spechtMultiplicity ρ lam := by
  obtain ⟨e,he⟩ := spechtDecomposition ρ
  rw [sortingRank_diagonal (ρ := ρ) (e := e) he lam, sortingRank_self, mul_one]

/-- Theorem 5.4 for all finite-dimensional left modules. -/
def SortingRank : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n) (V : Type*) [AddCommGroup V] [Module (ColorField n) V]
    [Module.Finite (ColorField n) V]
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V),
    finrank (ColorField n) (LinearMap.range (partitionSortingMap lam (tau n)
      (fun i => ρ (generator n (tau n) i)))) = spechtMultiplicity ρ lam

/-- The rank in Theorem 5.4 is exactly the multiplicity of the specified Specht module. -/
theorem sortingRank : SortingRank := by
  intro n lam V _ _ _ ρ
  exact rank_eq_spechtMultiplicity ρ lam

end LeanSF.QtKostka
