module

public import Papers.QtKostka.OddLevels

/-!
# The decreasing lexicographic order on partitions

The shape key is the row vector padded with zeros to length n.
A nonzero off-diagonal ordinary Kostka number occurs strictly earlier,
which allows subtraction in the order prescribed by the manuscript.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ}

/-- The lexicographic comparison on padded row lengths. -/
def shapeKey (lam : Nat.Partition n) : Lex (Fin n → ℕ) :=
  toLex (fun i => partitionPaddedRow lam i)

/-- The first n entries include all possible nonzero rows. -/
theorem shapeKey_injective (n : ℕ) : Function.Injective (shapeKey (n := n)) := by
  intro a b h
  exact partitionPaddedRow_injective a b (N := n) (partitionLength_le_degree a)
    (partitionLength_le_degree b) (fun i => congrFun (toLex.injective h) i)

/-- At a first difference the dominating partition must have the larger entry. -/
theorem shapeKey_le (h : partitionDominanceLE lam μ) : shapeKey lam ≤ shapeKey μ := by
  by_contra! hl
  obtain ⟨i,he,hi⟩ := hl
  have hp : partitionRowPrefix μ i.val = partitionRowPrefix lam i.val := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji := Finset.mem_range.mp hj
    exact he ⟨j,hji.trans i.isLt⟩ hji
  have hu := h (i.val+1)
  rw [partitionRowPrefix_succ, partitionRowPrefix_succ, hp] at hu
  exact (Nat.le_of_add_le_add_left hu).not_gt hi

/-- All earlier shapes in the decreasing order in Definition 1.6. -/
noncomputable def earlierShapes (lam : Nat.Partition n) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun ν => shapeKey lam < shapeKey ν

/-- An earlier shape has fewer predecessors. -/
theorem earlierShapes_lt (h : μ ∈ earlierShapes lam) :
    (earlierShapes μ).card < (earlierShapes lam).card := by
  apply Finset.card_lt_card
  refine ⟨?_,fun hs => (lt_irrefl (shapeKey μ)) (Finset.mem_filter.mp (hs h)).2⟩
  intro ν hν
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ((Finset.mem_filter.mp h).2).trans (Finset.mem_filter.mp hν).2⟩

/-- The off-diagonal contributions have already been processed in the specified order. -/
theorem mem_earlierShapes (hne : μ ≠ lam) (h : kostkaCount μ (partitionRow lam) ≠ 0) :
    μ ∈ earlierShapes lam :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (shapeKey_le (kostkaCount_dominance h)).lt_of_ne ((shapeKey_injective n).ne hne.symm)⟩

/-- Split a full sum into the shape itself and its prescribed predecessors. -/
theorem kostka_sum_earlier (lam : Nat.Partition n) (f : Nat.Partition n → ℕ) :
    (∑ μ, kostkaCount μ (partitionRow lam) * f μ) =
    f lam + ∑ μ ∈ earlierShapes lam, kostkaCount μ (partitionRow lam) * f μ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lam), kostkaCount_self, one_mul]
  congr 1
  symm
  apply Finset.sum_subset
  · intro μ hμ
    exact Finset.mem_erase.mpr ⟨ne_of_apply_ne shapeKey (Finset.mem_filter.mp hμ).2.ne',
      Finset.mem_univ _⟩
  · intro μ hμ hn
    have he := not_not.mp (mt (mem_earlierShapes (Finset.mem_erase.mp hμ).1) hn)
    rw [he, zero_mul]

/-- Injectivity of this natural number transform by successive cancellation. -/
theorem kostka_sum_injective {f g : Nat.Partition n → ℕ}
    (h : ∀ lam : Nat.Partition n, (∑ μ, kostkaCount μ (partitionRow lam) * f μ) =
      ∑ μ, kostkaCount μ (partitionRow lam) * g μ) (lam : Nat.Partition n) :
    f lam = g lam := by
  have he := h lam
  rw [kostka_sum_earlier, kostka_sum_earlier] at he
  have hs : (∑ μ ∈ earlierShapes lam, kostkaCount μ (partitionRow lam) * f μ) =
      ∑ μ ∈ earlierShapes lam, kostkaCount μ (partitionRow lam) * g μ := by
    apply Finset.sum_congr rfl
    intro μ hμ
    rw [kostka_sum_injective h μ]
  rw [hs] at he
  exact Nat.add_right_cancel he
termination_by (earlierShapes lam).card
decreasing_by exact earlierShapes_lt hμ

end LeanSF.QtKostka
