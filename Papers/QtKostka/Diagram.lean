module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The reading word and the column labels

The row coordinate of a cell increases upwards. Both coordinates are
zero-based. The reading order uses decreasing row and then increasing
column, whereas the labels count cells downwards from the right, skipping
one value at every change of column.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram

variable {n : ℕ}

/-- The cells of the French diagram, with row as first coordinate. -/
abbrev Cell (μ : Nat.Partition n) := ↥(ofPartition μ).cells

/-- The number of cells in the diagram of a partition. -/
theorem card_cell (μ : Nat.Partition n) : Fintype.card (Cell μ) = n :=
  (Fintype.card_coe _).trans (card_ofPartition μ)

/-- Length of the bottom row. -/
def width (μ : Nat.Partition n) : ℕ := (ofPartition μ).rowLen 0

/-- The bottom row is a subset of the diagram. -/
theorem width_le (μ : Nat.Partition n) : width μ ≤ n := by
  rw [width, rowLen_eq_card]
  exact (Finset.card_filter_le _ _).trans (card_ofPartition μ).le

variable {μ : Nat.Partition n}

/-- Each column occurring in a cell lies inside the bottom row. -/
theorem col_lt_width (u : Cell μ) : u.val.2 < width μ := by
  apply mem_iff_lt_rowLen.mp
  exact (ofPartition μ).up_left_mem (Nat.zero_le _) le_rfl u.property

/-- Read the highest row first and each row from left to right. -/
def readingKey (u : Cell μ) : ℕᵒᵈ ×ₗ ℕ := toLex (OrderDual.toDual u.val.1, u.val.2)

/-- The reading key remembers the whole cell. -/
theorem readingKey_injective (μ : Nat.Partition n) :
    Function.Injective (readingKey (μ := μ)) := by
  intro u v h
  have e := toLex.injective h
  exact Subtype.ext (Prod.ext (OrderDual.toDual.injective (congrArg Prod.fst e))
    (congrArg Prod.snd e))

/-- The order used exclusively for reading cells. -/
noncomputable abbrev readingOrder (μ : Nat.Partition n) : LinearOrder (Cell μ) :=
  LinearOrder.lift' readingKey (readingKey_injective μ)

/-- The bijection from reading positions to the cells. -/
noncomputable def reading (μ : Nat.Partition n) : Fin n ≃ Cell μ := by
  let _ : LinearOrder (Cell μ) := readingOrder μ
  exact (Fintype.orderIsoFinOfCardEq (Cell μ) (card_cell μ)).toEquiv

/-- Comparison in the reading word in terms of the actual row and column. -/
theorem reading_lt_iff (μ : Nat.Partition n) (i j : Fin n) :
    i < j ↔ (reading μ j).val.1 < (reading μ i).val.1 ∨
      (reading μ i).val.1 = (reading μ j).val.1 ∧
      (reading μ i).val.2 < (reading μ j).val.2 := by
  let _ : LinearOrder (Cell μ) := readingOrder μ
  let e := Fintype.orderIsoFinOfCardEq (Cell μ) (card_cell μ)
  have h : i < j ↔ readingKey (reading μ i) < readingKey (reading μ j) :=
    (@OrderIso.lt_iff_lt (Fin n) (Cell μ) _ (readingOrder μ).toPartialOrder.toPreorder
      e i j).symm
  exact h.trans Prod.Lex.toLex_lt_toLex

/-- The inverse comparison is valid for any two cells. -/
theorem position_lt_iff (u v : Cell μ) :
    (reading μ).symm u < (reading μ).symm v ↔
      v.val.1 < u.val.1 ∨ u.val.1 = v.val.1 ∧ u.val.2 < v.val.2 := by
  rw [reading_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- A cell one row below, provided that the original cell is off the bottom. -/
def below (u : Cell μ) (h : 0 < u.val.1) : Cell μ :=
  ⟨(u.val.1 - 1, u.val.2), (ofPartition μ).up_left_mem (by omega : u.val.1 - 1 ≤ u.val.1)
    le_rfl u.property⟩

/-- The lower neighbor occurs strictly later. -/
theorem position_lt_below (u : Cell μ) (h : 0 < u.val.1) :
    (reading μ).symm u < (reading μ).symm (below u h) :=
  (position_lt_iff _ _).mpr (.inl (Nat.sub_lt h (by decide)))

/-- The cells counted up through a given cell, traversing the columns downwards
from the right. -/
def labelPrefix (u : Cell μ) : Finset (Cell μ) :=
  Finset.univ.filter fun v =>
    u.val.2 < v.val.2 ∨ u.val.2 = v.val.2 ∧ u.val.1 ≤ v.val.1

/-- The column label counts visited cells and the skipped integers between columns. -/
def boxLabel (u : Cell μ) : ℕ :=
  (labelPrefix u).card + (width μ - 1 - u.val.2)

/-- Each cell lies in its own inclusive prefix. -/
theorem mem_labelPrefix (u : Cell μ) : u ∈ labelPrefix u :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inr ⟨rfl, le_rfl⟩⟩

/-- Exactly one value is skipped for each column strictly to the right. -/
theorem boxLabel_bounds (u : Cell μ) :
    1 ≤ boxLabel u ∧ boxLabel u ≤ n + width μ - 1 ∧ boxLabel u ≤ 2 * n := by
  have hp := Finset.card_pos.mpr ⟨u, mem_labelPrefix u⟩
  have hu := Finset.card_le_univ (labelPrefix u)
  rw [card_cell] at hu
  have := col_lt_width u
  have := width_le μ
  unfold boxLabel
  omega

/-- Moving to a column on the left, or down within a column, strictly enlarges
the inclusive prefix. -/
theorem labelPrefix_card_lt (u v : Cell μ)
    (h : v.val.2 < u.val.2 ∨ v.val.2 = u.val.2 ∧ v.val.1 < u.val.1) :
    (labelPrefix u).card < (labelPrefix v).card := by
  apply Finset.card_lt_card
  constructor
  · intro w hw
    have := (Finset.mem_filter.mp hw).2
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by omega⟩
  · intro he
    have := (Finset.mem_filter.mp (he (mem_labelPrefix v))).2
    omega

/-- The gap between neighboring columns prevents a difference of one across them. -/
theorem boxLabel_gap (u v : Cell μ) (h : v.val.2 < u.val.2) :
    boxLabel u + 1 < boxLabel v := by
  have := labelPrefix_card_lt u v (.inl h)
  have := col_lt_width u
  unfold boxLabel
  omega

/-- No two distinct cells receive the same label. -/
theorem boxLabel_injective (μ : Nat.Partition n) : Function.Injective (boxLabel (μ := μ)) := by
  intro u v e
  have hc : u.val.2 = v.val.2 := by
    rcases lt_trichotomy u.val.2 v.val.2 with h | h | h
    · have := boxLabel_gap v u h
      omega
    · exact h
    · have := boxLabel_gap u v h
      omega
  apply Subtype.ext
  refine Prod.ext ?_ hc
  unfold boxLabel at e
  rcases lt_trichotomy u.val.1 v.val.1 with h | h | h
  · have := labelPrefix_card_lt v u (.inr ⟨hc, h⟩)
    omega
  · exact h
  · have := labelPrefix_card_lt u v (.inr ⟨hc.symm, h⟩)
    omega

/-- Consecutive entries down a column differ by one. -/
theorem boxLabel_below (u : Cell μ) (h : 0 < u.val.1) :
    boxLabel (below u h) = boxLabel u + 1 := by
  have hp : labelPrefix (below u h) = insert (below u h) (labelPrefix u) := by
    ext v
    rw [Finset.mem_insert, labelPrefix, labelPrefix, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Subtype.ext_iff, below, Prod.ext_iff]
    omega
  have hn : below u h ∉ labelPrefix u := by
    simp only [labelPrefix, Finset.mem_filter, below]
    omega
  unfold boxLabel
  rw [hp, Finset.card_insert_of_notMem hn]
  change (labelPrefix u).card + 1 + (width μ - 1 - u.val.2) = _
  omega

end LeanSF.QtKostka
