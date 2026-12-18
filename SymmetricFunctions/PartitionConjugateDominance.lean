module

public import SymmetricFunctions.PartitionDominance
public import SymmetricFunctions.DiagramPrefixCounts

/-! Genuine partition dominance is reversed by actual Young-diagram conjugation, proved through row/column rectangle counts. -/

@[expose] public section

namespace LeanSF

theorem partitionRowPrefix_card {n : ℕ} (μ : Nat.Partition n) (k : ℕ) :
    partitionRowPrefix μ k =
      ((YoungDiagram.ofPartition μ).cells.filter (fun c => c.1 < k)).card :=
  (diagramRowPrefix_card (YoungDiagram.ofPartition μ) k).symm

theorem partitionConjugatePrefix_card {n : ℕ} (μ : Nat.Partition n) (l : ℕ) :
    partitionRowPrefix μ.conjugate l =
      ((YoungDiagram.ofPartition μ).cells.filter (fun c => c.2 < l)).card := by
  unfold partitionRowPrefix partitionPaddedRow
  simp only [Nat.Partition.conjugate, YoungDiagram.ofPartition_toPartition, YoungDiagram.rowLen_transpose]
  exact (diagramColPrefix_card (YoungDiagram.ofPartition μ) l).symm

theorem partition_prefix_rectangle_le {n : ℕ} (μ : Nat.Partition n) (k l : ℕ) :
    partitionRowPrefix μ k + partitionRowPrefix μ.conjugate l ≤ n + k * l := by
  rw [partitionRowPrefix_card, partitionConjugatePrefix_card]
  simpa only [YoungDiagram.card_ofPartition] using diagram_prefix_rectangle_le (YoungDiagram.ofPartition μ) k l

theorem partition_prefix_rectangle_eq {n : ℕ} (μ : Nat.Partition n) (l : ℕ) :
    partitionRowPrefix μ ((YoungDiagram.ofPartition μ).colLen l) + partitionRowPrefix μ.conjugate l =
      n + (YoungDiagram.ofPartition μ).colLen l * l := by
  rw [partitionRowPrefix_card, partitionConjugatePrefix_card]
  simpa only [YoungDiagram.card_ofPartition] using diagram_prefix_rectangle_eq (YoungDiagram.ofPartition μ) l

theorem partitionDominanceLE_conjugate {n : ℕ} {μ ν : Nat.Partition n}
    (h : partitionDominanceLE μ ν) : partitionDominanceLE ν.conjugate μ.conjugate := by
  intro l
  have hμ := partition_prefix_rectangle_eq μ l
  have hν := partition_prefix_rectangle_le ν ((YoungDiagram.ofPartition μ).colLen l) l
  have hp := h ((YoungDiagram.ofPartition μ).colLen l)
  omega

theorem partitionDominanceLE_conjugate_iff {n : ℕ} (μ ν : Nat.Partition n) :
    partitionDominanceLE μ ν ↔ partitionDominanceLE ν.conjugate μ.conjugate := by
  constructor
  · exact partitionDominanceLE_conjugate
  · intro h
    have hh := partitionDominanceLE_conjugate h
    simpa only [Nat.Partition.conjugate_conjugate] using hh

def partitionConjugateEquiv (n : ℕ) : Nat.Partition n ≃ Nat.Partition n where
  toFun := Nat.Partition.conjugate
  invFun := Nat.Partition.conjugate
  left_inv := Nat.Partition.conjugate_conjugate
  right_inv := Nat.Partition.conjugate_conjugate

@[simp] theorem partitionConjugateEquiv_apply (n : ℕ) (μ : Nat.Partition n) :
    partitionConjugateEquiv n μ = μ.conjugate := rfl

@[simp] theorem partitionConjugateEquiv_symm_apply (n : ℕ) (μ : Nat.Partition n) :
    (partitionConjugateEquiv n).symm μ = μ.conjugate := rfl

end LeanSF
