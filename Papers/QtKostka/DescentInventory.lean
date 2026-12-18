module

public import Papers.QtKostka.CochargeOdd

/-!
# The multiset deletion algorithm

Use the actual content words before deletion. Each predecessor is
processed recursively with strictly fewer predecessors. The arithmetic
of the algorithm is independent of the oddness test.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ}

/-- One descent set for each word of the required degree, before deletion. -/
noncomputable def descentInput (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    Multiset (Finset (Fin n)) :=
  (Finset.univ.filter (fun w : OutputWord lam => fillingDegree μ w.val = d)).val.map
    (fun w => descents μ w.val)

/-- Definition 1.6. The smaller recursive calls are at earlier partitions
in decreasing lexicographic order. The subtraction is proved exact below. -/
noncomputable def descentInventory (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    Multiset (Finset (Fin n)) :=
  descentInput μ d lam - ∑ ν ∈ (earlierShapes lam).attach,
    kostkaCount ν.val (partitionRow lam) • descentInventory μ d ν.val
termination_by (earlierShapes lam).card
decreasing_by exact earlierShapes_lt ν.property

/-- All requested copies of previous lists, with exactly the indicated coefficients. -/
noncomputable def deletionDemand (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    Multiset (Finset (Fin n)) :=
  ∑ ν ∈ earlierShapes lam, kostkaCount ν (partitionRow lam) • descentInventory μ d ν

/-- The equivalent formula in terms of all predecessor shapes. -/
theorem descentInventory_sub (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    descentInventory μ d lam = descentInput μ d lam - deletionDemand μ d lam := by
  rw [descentInventory, deletionDemand, ← Finset.sum_attach (earlierShapes lam)]

/-- The target multiset used to check the algorithm, specified without recursion. -/
noncomputable def oddInventory (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    Multiset (Finset (Fin n)) :=
  (oddLevel lam μ d).val.map (fun w => descents μ w.val)

/-- Multiplicity of D before any deletions. -/
theorem count_descentInput (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n)
    (D : Finset (Fin n)) :
    (descentInput μ d lam).count D = (exactContent μ d D (partitionRow lam)).card := by
  rw [descentInput, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
  symm
  apply Finset.card_bij (fun w _ => w.val)
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩,w.property.symm⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro w hw
    obtain ⟨hv,hd⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨w,hd.symm⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩,rfl⟩

/-- Multiplicity of D among the odd words. -/
theorem count_oddInventory (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n)
    (D : Finset (Fin n)) :
    (oddInventory μ d lam).count D = (exactOdd lam μ d D).card := by
  rw [oddInventory, Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
  simpa only [eq_comm (a := D)] using oddLevel_filter_card lam μ d D

end LeanSF.QtKostka
