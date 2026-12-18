module

public import Papers.QtKostka.CochargeCounts

/-!
# The two decompositions of a degree fiber

Take dimensions of the invariant subspace of the graded module.
The result is a natural number identity counting pairs of an SSYT
and an odd filling, with the original degree and descent set fixed.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Module
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ}

/-- Exact cardinality at a fixed pair of statistics, for every weak composition. -/
theorem exactContent_card_sum (μ : Nat.Partition n) (D : Finset (Fin n))
    (d : ℕ) (hα : IsWeakComposition n α) :
    (exactContent μ d D α).card =
      ∑ lam : Nat.Partition n, kostkaCount lam α * (exactOdd lam μ d D).card := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  rw [← finrank_firstLayerInvariants μ D d hα,
    finrank_moduleInvariants (firstLayerAction μ D d) hα]
  apply Finset.sum_congr rfl
  intro lam _
  rw [exactOdd_card_multiplicity, mul_comm]

/-- The entire original set of odd words, before fixing degree or descent set. -/
noncomputable def oddWords (lam μ : Nat.Partition n) : Finset (OutputWord lam) :=
  Finset.univ.filter (OddFilling (lam := lam) μ)

/-- Odd words in a single degree. -/
noncomputable def oddLevel (lam μ : Nat.Partition n) (d : ℕ) : Finset (OutputWord lam) :=
  (oddWords lam μ).filter fun w => fillingDegree μ w.val = d

/-- Reindex the left side by the value of D. -/
theorem degree_card_sum_descents (μ : Nat.Partition n) (d : ℕ) (α : Fin k → ℕ) :
    (Finset.univ.filter (fun w : ContentWords n α => fillingDegree μ w.val = d)).card =
      ∑ D : Finset (Fin n), (exactContent μ d D α).card := by
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
    (f := fun w : ContentWords n α => descents μ w.val) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro D _
  symm
  apply Finset.card_bij (fun w _ => w.val)
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩,w.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro w hw
    obtain ⟨hv,hd⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨w,hd⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩,rfl⟩

/-- Refine each odd level by the original descent set. -/
theorem oddLevel_filter_card (lam μ : Nat.Partition n) (d : ℕ) (D : Finset (Fin n)) :
    ((oddLevel lam μ d).filter fun w => descents μ w.val = D).card =
      (exactOdd lam μ d D).card := by
  symm
  apply Finset.card_bij (fun w _ => w.val)
  · intro w hw
    obtain ⟨hd,ho⟩ := mem_exactOdd.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho⟩,hd⟩,w.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro w hw
    obtain ⟨hv,hD⟩ := Finset.mem_filter.mp hw
    obtain ⟨ho,hd⟩ := Finset.mem_filter.mp hv
    exact ⟨⟨w,hD⟩,mem_exactOdd.mpr ⟨hd,(Finset.mem_filter.mp ho).2⟩,rfl⟩

/-- Summing these fibers counts precisely all odd words of a given degree. -/
theorem oddLevel_card (lam μ : Nat.Partition n) (d : ℕ) :
    (oddLevel lam μ d).card = ∑ D : Finset (Fin n), (exactOdd lam μ d D).card := by
  rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ)
    (f := fun w : OutputWord lam => descents μ w.val) (fun _ _ => Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun D _ => oddLevel_filter_card lam μ d D

/-- Counting all words in degree d via the odd words of each partition content. -/
theorem degree_card_odd (μ : Nat.Partition n) (hα : IsWeakComposition n α) (d : ℕ) :
    (Finset.univ.filter (fun w : ContentWords n α => fillingDegree μ w.val = d)).card =
      ∑ lam : Nat.Partition n, kostkaCount lam α * (oddLevel lam μ d).card := by
  rw [degree_card_sum_descents]
  simp only [exactContent_card_sum μ _ d hα, oddLevel_card, Finset.mul_sum]
  rw [Finset.sum_comm]

end LeanSF.QtKostka
