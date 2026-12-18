module

public import Papers.QtKostka.Diagram

/-!
# Endpoints of the column labeling

Read each column from its uppermost cell to the bottom one,
working from right to left. Identify the first and last labels and
prove that exactly one integer is skipped between neighboring columns.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- Each genuine column has both endpoints in the diagram. -/
theorem column_endpoints (μ : Nat.Partition n) (j : ℕ) (h : j < width μ) :
    ∃ u v : Cell μ, u.val.2 = j ∧ u.val.1 + 1 = (ofPartition μ).colLen j ∧
      v.val = (0,j) := by
  have hv : (0,j) ∈ ofPartition μ := mem_iff_lt_rowLen.mpr h
  have hc := mem_iff_lt_colLen.mp hv
  refine ⟨⟨((ofPartition μ).colLen j - 1,j), mem_iff_lt_colLen.mpr ?_⟩,⟨(0,j),hv⟩,
    rfl, Nat.sub_add_cancel hc, rfl⟩
  exact Nat.sub_lt hc (by decide)

/-- The only box of a column weakly above its top is that top box. -/
theorem cell_above_top {u v : Cell μ} (hu : u.val.1 + 1 = (ofPartition μ).colLen u.val.2)
    (hc : u.val.2 = v.val.2) (hr : u.val.1 ≤ v.val.1) : v = u := by
  have h := mem_iff_lt_colLen.mp v.property
  rw [← hc, ← hu] at h
  exact Subtype.ext (Prod.ext (le_antisymm (Nat.le_of_lt_succ h) hr) hc.symm)

/-- The rightmost top box has label one. -/
theorem boxLabel_first (u : Cell μ) (ht : u.val.1 + 1 = (ofPartition μ).colLen u.val.2)
    (hr : u.val.2 + 1 = width μ) : boxLabel u = 1 := by
  have he : labelPrefix u = {u} := by
    ext v
    rw [Finset.mem_singleton]
    constructor
    · intro hv
      rcases (Finset.mem_filter.mp hv).2 with ha | ⟨hc,h⟩
      · have := col_lt_width v
        omega
      exact cell_above_top ht hc h
    rintro rfl
    exact mem_labelPrefix _
  rw [boxLabel, he, Finset.card_singleton]
  omega

/-- Cross from a bottom cell to the top of the column immediately to its left. -/
theorem boxLabel_skip (u v : Cell μ) (hu : u.val.1 = 0)
    (hv : v.val.1 + 1 = (ofPartition μ).colLen v.val.2)
    (hc : v.val.2 + 1 = u.val.2) : boxLabel v = boxLabel u + 2 := by
  have he : labelPrefix v = insert v (labelPrefix u) := by
    ext a
    rw [Finset.mem_insert]
    constructor
    · intro h
      rcases (Finset.mem_filter.mp h).2 with hl | ⟨he,hg⟩
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      exact Or.inl (cell_above_top hv he hg)
    rintro (rfl | h)
    · exact mem_labelPrefix _
    · have hh := (Finset.mem_filter.mp h).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by omega)⟩
  have hn : v ∉ labelPrefix u := by
    intro h
    have := (Finset.mem_filter.mp h).2
    omega
  have := col_lt_width u
  rw [boxLabel, boxLabel, he, Finset.card_insert_of_notMem hn]
  omega

/-- The bottom left box is the final label. -/
theorem boxLabel_last (u : Cell μ) (hr : u.val.1 = 0) (hc : u.val.2 = 0) :
    boxLabel u = n + width μ - 1 := by
  have he : labelPrefix u = Finset.univ := by
    ext v
    simp only [labelPrefix, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have := col_lt_width u
  rw [boxLabel, he, Finset.card_univ, card_cell]
  omega

end LeanSF.QtKostka
