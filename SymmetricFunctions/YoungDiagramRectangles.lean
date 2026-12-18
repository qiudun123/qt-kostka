module

public import SymmetricFunctions.YoungDiagramCoordinates

/-! Actual rectangular diagrams, transpose, and the one-row/one-column partition semantics. -/

@[expose] public section

namespace LeanSF

def rectangleDiagram (rows cols : ℕ) : YoungDiagram where
  cells := Finset.range rows ×ˢ Finset.range cols
  isLowerSet := by
    intro a b hab hb
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hb ⊢
    exact ⟨lt_of_le_of_lt hab.1 hb.1, lt_of_le_of_lt hab.2 hb.2⟩

@[simp] theorem mem_rectangleDiagram (rows cols : ℕ) (c : ℕ × ℕ) :
    c ∈ rectangleDiagram rows cols ↔ c.1 < rows ∧ c.2 < cols := by
  simp [rectangleDiagram]

@[simp] theorem card_rectangleDiagram (rows cols : ℕ) : (rectangleDiagram rows cols).card = rows * cols := by
  simp [rectangleDiagram, YoungDiagram.card]

theorem transpose_rectangleDiagram (rows cols : ℕ) :
    (rectangleDiagram rows cols).transpose = rectangleDiagram cols rows := by
  apply SetLike.ext
  intro c
  simp only [YoungDiagram.mem_transpose, mem_rectangleDiagram, Prod.fst_swap, Prod.snd_swap]
  exact and_comm

theorem partitionDiagram_indiscrete (n : ℕ) :
    YoungDiagram.ofPartition (Nat.Partition.indiscrete n) = rectangleDiagram 1 n := by
  apply SetLike.ext
  rintro ⟨i, j⟩
  cases n with
  | zero => simp [YoungDiagram.ofPartition, YoungDiagram.mem_ofRowLens]
  | succ n =>
    by_cases hi : i = 0
    · subst i
      simp [YoungDiagram.ofPartition, YoungDiagram.mem_ofRowLens]
    · have hi1 : ¬ i < 1 := by omega
      simp [YoungDiagram.ofPartition, YoungDiagram.mem_ofRowLens, hi1]

theorem partitionDiagram_conjugate {n : ℕ} (μ : Nat.Partition n) :
    YoungDiagram.ofPartition μ.conjugate = (YoungDiagram.ofPartition μ).transpose := by
  simp only [Nat.Partition.conjugate, YoungDiagram.ofPartition_toPartition]

theorem partitionDiagram_conjugate_indiscrete (n : ℕ) :
    YoungDiagram.ofPartition (Nat.Partition.indiscrete n).conjugate = rectangleDiagram n 1 := by
  rw [partitionDiagram_conjugate, partitionDiagram_indiscrete, transpose_rectangleDiagram]

end LeanSF
