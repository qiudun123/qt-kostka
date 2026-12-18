module

public import Papers.QtKostka.NumberBoxes

/-!
# Descent witnesses and runs of equal entries

Keep the entries in an arbitrary linear order. The proof produces
the forced strict step between the labels of two vertically ordered boxes.
For tied entries it also locates the labels in the original reading order.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalWords
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {L : Type*} [LinearOrder L] {i j : Fin n}

/-- Every increase of row number has a first step above the initial row. -/
theorem row_rise_descent (x : SYT lam) (hij : i < j)
    (hr : rowAt lam (x.val.symm i) < rowAt lam (x.val.symm j)) :
    ∃ u ∈ tableauDes x, i ≤ left u ∧ right u ≤ j := by
  let h (a : Fin n) := rowAt lam (x.val.symm a)
  let S := Finset.univ.filter (fun a : Fin n => i < a ∧ h i < h a)
  have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,hr⟩
  let b := S.min' ⟨j,hj⟩
  have hb : b ∈ S := S.min'_mem _
  obtain ⟨hi,hb'⟩ := (Finset.mem_filter.mp hb).2
  have hm : b ≤ j := S.min'_le j hj
  let u : Fin (n-1) := ⟨b.val-1, by omega⟩
  have hu : right u = b := Fin.ext (Nat.sub_add_cancel (by omega))
  have hl : i ≤ left u := by change i.val ≤ b.val-1; omega
  have he : h (left u) ≤ h i := by
    by_contra! hc
    have hne : i ≠ left u := by intro e; rw [e] at hc; exact (lt_irrefl _ hc)
    have ha : left u ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl.lt_of_ne hne,hc⟩
    exact (left_lt_right u).not_ge (hu.le.trans (show b ≤ left u from S.min'_le _ ha))
  refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩, hl, hu.le.trans hm⟩
  rw [hu]
  exact he.trans_lt hb'

/-- The strict inequality in a column comes with an explicit descent between its labels. -/
theorem cut_column_witness (x : SYT lam) {v : Fin n → L} (hv : IsOrdinary (tableauDes x) v)
    {a b : Fin n} (hr : rowAt lam a < rowAt lam b) (hc : colAt lam a = colAt lam b) :
    ∃ u ∈ tableauDes x, x.val a ≤ left u ∧ right u ≤ x.val b ∧
      v (x.val a) ≤ v (left u) ∧ v (left u) < v (right u) ∧ v (right u) ≤ v (x.val b) := by
  obtain ⟨u,hu,hle,hge⟩ := row_rise_descent x (x.property.2 hr hc)
    (by simpa only [Equiv.symm_apply_apply] using hr)
  exact ⟨u,hu,hle,hge,hv.1 hle,hv.2 u hu,hv.1 hge⟩

/-- Equal entries never move up and, if in one row, move strictly to the right. -/
theorem cut_equal_run (x : SYT lam) {v : Fin n → L} (hv : IsOrdinary (tableauDes x) v)
    (hij : i < j) (he : v i = v j) :
    rowAt lam (x.val.symm j) ≤ rowAt lam (x.val.symm i) ∧
    (rowAt lam (x.val.symm i) = rowAt lam (x.val.symm j) →
      colAt lam (x.val.symm i) < colAt lam (x.val.symm j)) := by
  constructor
  · by_contra! hr
    obtain ⟨u,hu,ha,hb⟩ := row_rise_descent x hij hr
    exact he.not_lt (((hv.1 ha).trans_lt (hv.2 u hu)).trans_le (hv.1 hb))
  · intro hr
    rcases lt_trichotomy (colAt lam (x.val.symm i)) (colAt lam (x.val.symm j)) with h|h|h
    · exact h
    · exact (hij.ne (x.val.symm.injective (index_ext hr h))).elim
    · have ht := x.property.1 hr.symm h
      rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at ht
      exact (hij.not_gt ht).elim

/-- Tie breaking by reading order recovers the original order of labels. -/
theorem cut_equal_position (x : SYT lam) {v : Fin n → L} (hv : IsOrdinary (tableauDes x) v)
    (hij : i < j) (he : v i = v j) : x.val.symm i < x.val.symm j := by
  obtain ⟨hr,hc⟩ := cut_equal_run x hv hij he
  rw [index_lt_iff]
  exact hr.lt_or_eq.imp id fun h => ⟨h.symm,hc h.symm⟩


end LeanSF.QtKostka
