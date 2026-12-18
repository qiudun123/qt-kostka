module

public import Papers.QtKostka.Complement

/-!
# Positions in the bounding rectangle

Row numbers in the diagram increase upwards. We count from the top left
of its rectangular hull, retaining positions outside the diagram. Unlike
the finite indices of cells, the rectangle numbers start at one.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram

variable {n : ℕ} {μ : Nat.Partition n} {i j : Fin n}

/-- Height of the first column and hence of the rectangular hull. -/
def rectangleHeight (μ : Nat.Partition n) : ℕ := (ofPartition μ).colLen 0

/-- The size of the rectangular hull. -/
def rectangleSize (μ : Nat.Partition n) : ℕ := rectangleHeight μ * width μ

/-- The number h_i in the manuscript, including all missing cells of the hull. -/
noncomputable def rectangleNumber (μ : Nat.Partition n) (i : Fin n) : ℕ :=
  (rectangleHeight μ - (rowAt μ i + 1)) * width μ + colAt μ i + 1

/-- The bounding rectangle contains every occupied row. -/
theorem rowAt_lt_height (μ : Nat.Partition n) (i : Fin n) : rowAt μ i < rectangleHeight μ := by
  apply mem_iff_lt_colLen.mp
  exact (ofPartition μ).up_left_mem le_rfl (Nat.zero_le _) (reading μ i).property

/-- Every occupied column belongs to the bottom row. -/
theorem colAt_lt_width (μ : Nat.Partition n) (i : Fin n) : colAt μ i < width μ :=
  col_lt_width (reading μ i)

/-- The distance of i from the bottom, in full rows, complements the rows above it. -/
theorem rectangleNumber_balance (μ : Nat.Partition n) (i : Fin n) :
    rectangleNumber μ i + (rowAt μ i + 1) * width μ =
      rectangleSize μ + colAt μ i + 1 := by
  have h := Nat.sub_add_cancel (rowAt_lt_height μ i)
  have he := congrArg (· * width μ) h
  rw [Nat.add_mul] at he
  simp only [Nat.succ_eq_add_one] at he
  unfold rectangleNumber rectangleSize
  omega

/-- All rectangle numbers are positive and at most the size of the hull. -/
theorem rectangleNumber_bounds (μ : Nat.Partition n) (i : Fin n) :
    0 < rectangleNumber μ i ∧ rectangleNumber μ i ≤ rectangleSize μ := by
  have he := rectangleNumber_balance μ i
  rw [Nat.add_mul, one_mul] at he
  have := colAt_lt_width μ i
  exact ⟨Nat.succ_pos _, by omega⟩

/-- The order of the occupied rectangle positions is exactly the reading order. -/
theorem rectangleNumber_strict (μ : Nat.Partition n) : StrictMono (rectangleNumber μ) := by
  intro i j hij
  have hi := rectangleNumber_balance μ i
  have hj := rectangleNumber_balance μ j
  rcases (index_lt_iff μ i j).mp hij with hr | ⟨hr, hc⟩
  · have hm := Nat.mul_le_mul_right (width μ) (Nat.succ_le_succ hr)
    rw [Nat.succ_mul] at hm
    simp only [Nat.succ_eq_add_one] at hm
    have := colAt_lt_width μ i
    omega
  · rw [hr] at hi
    omega

/-- The lower right corner is occupied whenever the shape is nonempty. -/
theorem exists_rectangle_end (μ : Nat.Partition n) (hn : 0 < n) :
    ∃ i, rectangleNumber μ i = rectangleSize μ := by
  have hw := colAt_lt_width μ ⟨0, hn⟩
  let u : Cell μ := ⟨(0, width μ - 1), mem_iff_lt_rowLen.mpr
    (show width μ - 1 < width μ by omega)⟩
  let i := (reading μ).symm u
  have hr : rowAt μ i = 0 := by simp [rowAt, i, u]
  have hc : colAt μ i = width μ - 1 := by simp [colAt, i, u]
  have he := rectangleNumber_balance μ i
  rw [hr, hc, zero_add, one_mul] at he
  exact ⟨i, by omega⟩

/-- Thus h_n is the full rectangular size. -/
theorem rectangleNumber_last (μ : Nat.Partition (n+1)) :
    rectangleNumber μ (Fin.last n) = rectangleSize μ := by
  obtain ⟨i, hi⟩ := exists_rectangle_end μ (Nat.succ_pos _)
  exact le_antisymm (rectangleNumber_bounds μ _).2
    (hi ▸ (rectangleNumber_strict μ).monotone (Fin.le_last i))

/-- The first equality of (A.5) for the actual lower neighbor. -/
theorem rectangleNumber_lower (hi : i ∈ descentDomain μ) :
    rectangleNumber μ (lower μ i) = rectangleNumber μ i + width μ := by
  obtain ⟨hr, hc⟩ := lower_spec hi
  have h := rectangleNumber_balance μ i
  have h' := rectangleNumber_balance μ (lower μ i)
  rw [hr, hc] at h'
  rw [Nat.add_mul, one_mul] at h
  omega

/-- The bottom sentinel case of (A.5). -/
theorem rectangleNumber_bottom (hi : i ∉ descentDomain μ) :
    rectangleSize μ < rectangleNumber μ i + width μ := by
  have hr := Nat.eq_zero_of_not_pos (mt mem_descentDomain.mpr hi)
  have h := rectangleNumber_balance μ i
  rw [hr, zero_add, one_mul] at h
  omega

/-- The lower-neighbor map is increasing on its entire nonsentinel domain. -/
theorem lower_strict (hi : i ∈ descentDomain μ) (hj : j ∈ descentDomain μ)
    (h : i < j) : lower μ i < lower μ j := by
  apply (rectangleNumber_strict μ).lt_iff_lt.mp
  rw [rectangleNumber_lower hi, rectangleNumber_lower hj]
  exact Nat.add_lt_add_right ((rectangleNumber_strict μ) h) _

/-- Comparing a position with the cutoff is equivalent to a rectangle inequality. -/
theorem rectangleNumber_lt_next_iff (μ : Nat.Partition n) (i j : Fin n) :
    rectangleNumber μ j < rectangleNumber μ i + width μ ↔ j.val < cutoff μ i := by
  by_cases hi : i ∈ descentDomain μ
  · rw [← rectangleNumber_lower hi, (rectangleNumber_strict μ).lt_iff_lt, cutoff, ite_eq_left hi]
    rfl
  · rw [cutoff, ite_eq_right hi]
    exact iff_of_true ((rectangleNumber_bounds μ j).2.trans_lt (rectangleNumber_bottom hi)) j.isLt

end LeanSF.QtKostka
