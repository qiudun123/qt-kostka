module

public import SymmetricFunctions.DiagramSpectralData
public import SymmetricFunctions.JacobiTrudiPadding
public import Mathlib.Algebra.Ring.GeomSum

/-! Exact row formulas for actual diagram B and candidate values with arbitrary sufficient padding. -/

@[expose] public section

namespace LeanSF.CoefficientField

theorem diagramB_eq_sum_rows (D : YoungDiagram) (N : ℕ) (hN : D.colLen 0 ≤ N) :
    diagramB D = ∑ i ∈ Finset.range N,
      (∑ j ∈ Finset.range (D.rowLen i), q ^ j) * t ^ i := by
  have hf : ∀ c ∈ D.cells, c.1 ∈ Finset.range N := by
    intro c hc
    have hc0 : (c.1, 0) ∈ D := D.up_left_mem (le_refl _) (Nat.zero_le _) hc
    exact Finset.mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hc0).trans_le hN)
  rw [diagramB_eq_sum, ← Finset.sum_fiberwise_of_maps_to hf cellParameterWeight]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ c ∈ D.row i, cellParameterWeight c) = _
  rw [YoungDiagram.row_eq_prod]
  simp only [Finset.sum_product, Finset.sum_singleton, cellParameterWeight]
  rw [← Finset.sum_mul]

theorem diagramCandidateEigenvalue_eq_sum_rows (D : YoungDiagram) (N : ℕ) (hN : D.colLen 0 ≤ N) :
    diagramCandidateEigenvalue D = t ^ N + (1 - t) *
      ∑ i ∈ Finset.range N, t ^ i * q ^ (D.rowLen i) := by
  have hm : M * (∑ i ∈ Finset.range N, (∑ j ∈ Finset.range (D.rowLen i), q ^ j) * t ^ i) =
      (1 - t) * ∑ i ∈ Finset.range N, t ^ i * (1 - q ^ (D.rowLen i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      M * ((∑ j ∈ Finset.range (D.rowLen i), q ^ j) * t ^ i) =
          (1 - t) * t ^ i * ((∑ j ∈ Finset.range (D.rowLen i), q ^ j) * (1 - q)) := by unfold M; ring
      _ = _ := by rw [geom_sum_mul_neg]; ring
  have hs : (∑ i ∈ Finset.range N, t ^ i * (1 - q ^ (D.rowLen i))) =
      (∑ i ∈ Finset.range N, t ^ i) - ∑ i ∈ Finset.range N, t ^ i * q ^ (D.rowLen i) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
  have hg : (1 - t) * (∑ i ∈ Finset.range N, t ^ i) = 1 - t ^ N := by
    rw [mul_comm]
    exact geom_sum_mul_neg t N
  rw [diagramCandidateEigenvalue, diagramB_eq_sum_rows D N hN, hm, hs, mul_sub, hg]
  ring

theorem partitionB_eq_sum_rows {n : ℕ} (μ : Nat.Partition n) (N : ℕ) (hN : partitionLength μ ≤ N) :
    partitionB μ = ∑ i ∈ Finset.range N,
      (∑ j ∈ Finset.range (partitionPaddedRow μ i), q ^ j) * t ^ i :=
  diagramB_eq_sum_rows (YoungDiagram.ofPartition μ) N hN

theorem partitionCandidateEigenvalue_eq_sum_rows {n : ℕ} (μ : Nat.Partition n)
    (N : ℕ) (hN : partitionLength μ ≤ N) :
    partitionCandidateEigenvalue μ = t ^ N + (1 - t) *
      ∑ i ∈ Finset.range N, t ^ i * q ^ (partitionPaddedRow μ i) :=
  diagramCandidateEigenvalue_eq_sum_rows (YoungDiagram.ofPartition μ) N hN

end LeanSF.CoefficientField
