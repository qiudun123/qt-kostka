module

public import Papers.QtKostka.Diagram
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The interval attacked by each reading position

All indices are zero-based. The sentinel for the bottom row is n. A separate
function with values in the finite index type fixes bottom positions, so that
no entry of a word is ever read at the sentinel.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ}

/-- Row of a reading position, counted upwards from zero. -/
noncomputable def rowAt (μ : Nat.Partition n) (i : Fin n) : ℕ := (reading μ i).val.1

/-- Column of a reading position, counted from the left. -/
noncomputable def colAt (μ : Nat.Partition n) (i : Fin n) : ℕ := (reading μ i).val.2

/-- The French reading order in row and column notation. -/
theorem index_lt_iff (μ : Nat.Partition n) (i j : Fin n) :
    i < j ↔ rowAt μ j < rowAt μ i ∨ rowAt μ i = rowAt μ j ∧ colAt μ i < colAt μ j :=
  reading_lt_iff μ i j

/-- A pair of row and column coordinates determines the index uniquely. -/
theorem index_ext {μ : Nat.Partition n} {i j : Fin n}
    (hr : rowAt μ i = rowAt μ j) (hc : colAt μ i = colAt μ j) : i = j :=
  (reading μ).injective (Subtype.ext (Prod.ext hr hc))

/-- Reading positions outside the bottom row, the possible descents. -/
noncomputable def descentDomain (μ : Nat.Partition n) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < rowAt μ i

/-- Off-bottom membership in terms of the row. -/
theorem mem_descentDomain {μ : Nat.Partition n} {i : Fin n} :
    i ∈ descentDomain μ ↔ 0 < rowAt μ i := by
  simp only [descentDomain, Finset.mem_filter, Finset.mem_univ, true_and]

/-- There is one bottom position per column. -/
theorem card_bottom (μ : Nat.Partition n) :
    (Finset.univ.filter fun i => rowAt μ i = 0).card = width μ := by
  rw [width, YoungDiagram.rowLen_eq_card]
  apply Finset.card_bij (fun i _ => (reading μ i).val)
  · intro i hi
    exact YoungDiagram.mem_row_iff.mpr ⟨(reading μ i).property, (Finset.mem_filter.mp hi).2⟩
  · exact fun i _ j _ h => (reading μ).injective (Subtype.ext h)
  · intro u hu
    obtain ⟨h, he⟩ := YoungDiagram.mem_row_iff.mp hu
    let v : Cell μ := ⟨u, h⟩
    refine ⟨(reading μ).symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [rowAt, Equiv.apply_symm_apply]
      exact he
    · rw [Equiv.apply_symm_apply]

/-- The descent domain has size n minus the bottom width. -/
theorem card_descentDomain (μ : Nat.Partition n) :
    (descentDomain μ).card = n - width μ := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (fun i => 0 < rowAt μ i)
  simp only [not_lt, Nat.le_zero, card_bottom, Finset.card_univ, Fintype.card_fin] at h
  unfold descentDomain
  omega

/-- The possible descents are exactly the first n minus the bottom width positions. -/
theorem descentDomain_iff {μ : Nat.Partition n} {i : Fin n} :
    i ∈ descentDomain μ ↔ i.val < n - width μ := by
  rw [← card_descentDomain]
  constructor
  · intro hi
    rw [← Fin.card_Iio i]
    apply Finset.card_lt_card
    constructor
    · intro j hj
      have h := (index_lt_iff μ j i).mp (Finset.mem_Iio.mp hj)
      rw [mem_descentDomain] at hi ⊢
      omega
    · intro h
      exact lt_irrefl i (Finset.mem_Iio.mp (h hi))
  · intro h
    by_contra he
    have sub : descentDomain μ ⊆ Finset.Iio i := by
      intro j hj
      have hi := mt mem_descentDomain.mpr he
      have hj' := mem_descentDomain.mp hj
      exact Finset.mem_Iio.mpr ((index_lt_iff μ j i).mpr (.inl (by omega)))
    have hc := Finset.card_le_card sub
    rw [Fin.card_Iio] at hc
    exact h.not_ge hc

/-- Position immediately below, fixing bottom positions. -/
noncomputable def lower (μ : Nat.Partition n) (i : Fin n) : Fin n :=
  if h : 0 < rowAt μ i then (reading μ).symm (below (reading μ i) h) else i

/-- The lower position of an off-bottom cell has the prescribed coordinates. -/
theorem lower_spec {μ : Nat.Partition n} {i : Fin n} (hi : i ∈ descentDomain μ) :
    rowAt μ (lower μ i) + 1 = rowAt μ i ∧ colAt μ (lower μ i) = colAt μ i := by
  have h := mem_descentDomain.mp hi
  rw [lower, dite_eq_left h]
  unfold rowAt colAt
  rw [Equiv.apply_symm_apply]
  exact ⟨Nat.sub_add_cancel h, rfl⟩

/-- Reading the lower entry uses a strictly later position. -/
theorem lt_lower {μ : Nat.Partition n} {i : Fin n} (hi : i ∈ descentDomain μ) :
    i < lower μ i := by
  have := (lower_spec hi).1
  exact (index_lt_iff μ i _).mpr (.inl (by omega))

/-- The operation of moving down one row is injective on its geometric domain. -/
theorem lower_injective {μ : Nat.Partition n} {i j : Fin n}
    (hi : i ∈ descentDomain μ) (hj : j ∈ descentDomain μ) (he : lower μ i = lower μ j) :
    i = j := by
  obtain ⟨hr, hc⟩ := lower_spec hi
  rw [he] at hr hc
  exact index_ext (hr.symm.trans (lower_spec hj).1) (hc.symm.trans (lower_spec hj).2)

/-- The cutoff r of the paper with the bottom sentinel n in zero-based indexing. -/
noncomputable def cutoff (μ : Nat.Partition n) (i : Fin n) : ℕ :=
  if i ∈ descentDomain μ then (lower μ i).val else n

/-- The cutoff is always strictly after the current index. -/
theorem lt_cutoff (μ : Nat.Partition n) (i : Fin n) : i.val < cutoff μ i := by
  unfold cutoff
  split
  · exact lt_lower ‹_›
  · exact i.isLt

/-- Boxes to the right in the same row. -/
def RightOf (μ : Nat.Partition n) (i j : Fin n) : Prop :=
  rowAt μ i = rowAt μ j ∧ colAt μ i < colAt μ j

/-- Geometric attacking pairs, horizontal or oblique. -/
def Attacks (μ : Nat.Partition n) (i j : Fin n) : Prop :=
  RightOf μ i j ∨ rowAt μ i = rowAt μ j + 1 ∧ colAt μ j < colAt μ i

/-- The geometric definition agrees with the open interval before the lower neighbor. -/
theorem attacks_iff (μ : Nat.Partition n) (i j : Fin n) :
    Attacks μ i j ↔ i < j ∧ j.val < cutoff μ i := by
  unfold Attacks RightOf cutoff
  rw [index_lt_iff μ]
  split
  · rename_i hi
    have hr := (lower_spec hi).1
    have hc := (lower_spec hi).2
    rw [← Fin.lt_def, index_lt_iff μ]
    omega
  · rename_i hi
    rw [mem_descentDomain] at hi
    omega

/-- The endpoint in the pair-count expression, never the sentinel. -/
noncomputable def comparisonIndex (μ : Nat.Partition n) (i j : Fin n) : Fin n :=
  ⟨min j.val (cutoff μ i), (min_le_left _ _).trans_lt j.isLt⟩

/-- For i strictly before j, the compared position is also strictly after i. -/
theorem lt_comparisonIndex (μ : Nat.Partition n) {i j : Fin n} (h : i < j) :
    i < comparisonIndex μ i j := lt_min (Fin.lt_def.mp h) (lt_cutoff μ i)

/-- Before the cutoff the second position itself is compared. -/
theorem comparisonIndex_before {μ : Nat.Partition n} {i j : Fin n}
    (h : j.val < cutoff μ i) : comparisonIndex μ i j = j :=
  Fin.ext (min_eq_left h.le)

/-- At or after the cutoff the lower position must exist and is compared. -/
theorem comparisonIndex_after {μ : Nat.Partition n} {i j : Fin n}
    (h : cutoff μ i ≤ j.val) : i ∈ descentDomain μ ∧ comparisonIndex μ i j = lower μ i := by
  unfold cutoff at h
  split at h
  · rename_i hi
    refine ⟨hi, Fin.ext ?_⟩
    simp only [comparisonIndex, cutoff, ite_eq_left hi, min_eq_right h]
  · exact (j.isLt.not_ge h).elim

end LeanSF.QtKostka
