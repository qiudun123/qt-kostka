module

public import Papers.QtKostka.ContentMoment
public import Papers.QtKostka.DiagramWords
public import Papers.QtKostka.UpperLeg

/-!
# The exponent in the original normalization

Compute the sum of the legs in two orders, first by the upper box
and then by the lower box. Thus every major index in the filling sum
is at most n(μ), even with repetitions in the alphabet.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- Macdonald's n(μ), with the bottom row carrying index zero. -/
noncomputable def rowMoment (μ : Nat.Partition n) : ℕ :=
  ∑ a, a.val * partitionRow μ a

/-- The additive form on boxes equals the weighted sum of row lengths. -/
theorem rowMoment_sum (μ : Nat.Partition n) :
    rowMoment μ = ∑ i, rowAt μ i := by
  let e := (reading μ).trans (rowPositions μ)
  have h (i : Fin n) : (initialWord μ (e i)).val = rowAt μ i := by
    change (initialWord μ (rowIndex (reading μ i))).val = _
    rw [initialWord_at]
    rfl
  simp_rw [← h]
  rw [Equiv.sum_comp e (fun j => (initialWord μ j).val), sum_by_letter (initialWord_content μ)
    (fun a => a.val)]
  unfold rowMoment
  exact Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _

/-- A box in row r has exactly r boxes strictly below it. -/
theorem boxes_below (μ : Nat.Partition n) (j : Fin n) :
    (Finset.univ.filter fun i => colAt μ i = colAt μ j ∧ rowAt μ i < rowAt μ j).card =
      rowAt μ j := by
  conv_rhs => rw [← Finset.card_range (rowAt μ j)]
  apply Finset.card_bij (fun i _ => rowAt μ i)
  · exact fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2.2
  · intro a ha b hb hr
    exact index_ext hr ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm)
  intro r hr
  have hl := Finset.mem_range.mp hr
  let v : Cell μ := ⟨(r,colAt μ j),(YoungDiagram.ofPartition μ).up_left_mem
    hl.le le_rfl (reading μ j).property⟩
  refine ⟨(reading μ).symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · rw [colAt, rowAt, Equiv.apply_symm_apply]
    exact ⟨rfl,hl⟩
  · rw [rowAt, Equiv.apply_symm_apply]

/-- Counting vertical pairs by their opposite endpoints. -/
theorem sum_leg (μ : Nat.Partition n) : (∑ i, leg μ i) = rowMoment μ := by
  rw [rowMoment_sum]
  simp only [leg,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [Finset.card_filter] using boxes_below μ j

/-- Each possible descent contributes the leg at the box below it.
Summation includes empty fibers at column tops. -/
theorem sum_descent_weight (μ : Nat.Partition n) :
    (∑ i ∈ descentDomain μ, (leg μ i + 1)) = rowMoment μ := by
  rw [← sum_leg, ← Finset.sum_fiberwise (descentDomain μ) (lower μ) (fun i => leg μ i + 1)]
  exact Finset.sum_congr rfl fun i _ => upperBox_weight μ i

/-- The actual descent sum is bounded by the full vertical weight. -/
theorem majorIndex_le_rowMoment {A : Type*} [LinearOrder A]
    (μ : Nat.Partition n) (w : Fin n → A) : majorIndex μ w ≤ rowMoment μ := by
  rw [← sum_descent_weight]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

end LeanSF.QtKostka
