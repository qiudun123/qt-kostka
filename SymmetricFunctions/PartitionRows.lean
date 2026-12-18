module

public import SymmetricFunctions.CompleteBasis
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Algebra.BigOperators.Fin

/-! Ordered rows and a finite integer complexity for partition-indexed bases. -/

@[expose] public section

namespace LeanSF

def partitionLength {n : ℕ} (μ : Nat.Partition n) : ℕ :=
  (YoungDiagram.ofPartition μ).colLen 0

def partitionRow {n : ℕ} (μ : Nat.Partition n) (i : Fin (partitionLength μ)) : ℕ :=
  (YoungDiagram.ofPartition μ).rowLen i

theorem partitionLength_eq_card {n : ℕ} (μ : Nat.Partition n) :
    partitionLength μ = μ.parts.card := by
  change (YoungDiagram.ofPartition μ).colLen 0 = μ.parts.card
  rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
    Multiset.length_sort]

theorem partitionRow_antitone {n : ℕ} (μ : Nat.Partition n) : Antitone (partitionRow μ) := by
  intro i j hij
  exact (YoungDiagram.ofPartition μ).rowLen_anti i j hij

theorem partitionRow_pos {n : ℕ} (μ : Nat.Partition n) (i : Fin (partitionLength μ)) :
    0 < partitionRow μ i := by
  rw [partitionRow, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
  exact i.isLt

theorem partitionRow_ofFn {n : ℕ} (μ : Nat.Partition n) :
    List.ofFn (partitionRow μ) = (YoungDiagram.ofPartition μ).rowLens := by
  apply List.ext_getElem
  · rw [List.length_ofFn, YoungDiagram.length_rowLens]
    rfl
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, YoungDiagram.get_rowLens, partitionRow]

theorem partitionRow_multiset {n : ℕ} (μ : Nat.Partition n) :
    (List.ofFn (partitionRow μ) : Multiset ℕ) = μ.parts := by
  rw [partitionRow_ofFn, YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

theorem partitionRow_sum {n : ℕ} (μ : Nat.Partition n) : ∑ i, partitionRow μ i = n := by
  rw [← List.sum_ofFn, ← Multiset.sum_coe, partitionRow_multiset, μ.parts_sum]

def partitionSquare {n : ℕ} (μ : Nat.Partition n) : ℕ := (μ.parts.map (fun i => i ^ 2)).sum

theorem partitionSquare_eq_sum {n : ℕ} (μ : Nat.Partition n) :
    partitionSquare μ = ∑ i, (partitionRow μ i) ^ 2 := by
  rw [partitionSquare, ← partitionRow_multiset μ, Multiset.map_coe, Multiset.sum_coe,
    ← List.ofFn_comp', List.sum_ofFn]

namespace SymmetricFunction

theorem completeProduct_eq_prod_rows (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    completeProduct R μ = ∏ i, complete R (partitionRow μ i) := by
  rw [completeProduct, ← partitionRow_multiset μ, Multiset.map_coe, Multiset.prod_coe,
    ← List.ofFn_comp', List.prod_ofFn]

end SymmetricFunction
end LeanSF
