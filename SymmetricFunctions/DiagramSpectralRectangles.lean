module

public import SymmetricFunctions.DiagramSpectralData
public import SymmetricFunctions.YoungDiagramRectangles
public import SymmetricFunctions.D0CompleteEigenfunctions
public import Mathlib.Algebra.Ring.GeomSum

/-! Rectangle candidate values and exact one-row/one-column agreement with the proved D0 eigenfunctions. -/

@[expose] public section

namespace LeanSF.CoefficientField

theorem diagramB_rectangle (rows cols : ℕ) :
    diagramB (rectangleDiagram rows cols) =
      (∑ j ∈ Finset.range cols, q ^ j) * (∑ i ∈ Finset.range rows, t ^ i) := by
  rw [diagramB_eq_sum]
  change (∑ c ∈ Finset.range rows ×ˢ Finset.range cols, q ^ c.2 * t ^ c.1) = _
  rw [Finset.sum_product]
  simp only
  simp_rw [← Finset.sum_mul]
  rw [← Finset.mul_sum]

theorem diagramCandidateEigenvalue_rectangle (rows cols : ℕ) :
    diagramCandidateEigenvalue (rectangleDiagram rows cols) = q ^ cols + t ^ rows - q ^ cols * t ^ rows := by
  have hf : M * ((∑ j ∈ Finset.range cols, q ^ j) * (∑ i ∈ Finset.range rows, t ^ i)) =
      (1 - q ^ cols) * (1 - t ^ rows) := by
    calc
      _ = ((∑ j ∈ Finset.range cols, q ^ j) * (1 - q)) *
          ((∑ i ∈ Finset.range rows, t ^ i) * (1 - t)) := by unfold M; ring
      _ = _ := by rw [geom_sum_mul_neg, geom_sum_mul_neg]
  rw [diagramCandidateEigenvalue, diagramB_rectangle, hf]
  ring

theorem partitionCandidateEigenvalue_indiscrete (n : ℕ) :
    partitionCandidateEigenvalue (Nat.Partition.indiscrete n) = parameterCompleteEigenvalue 0 n := by
  rw [partitionCandidateEigenvalue, partitionDiagram_indiscrete, diagramCandidateEigenvalue_rectangle]
  change q ^ n + t ^ 1 - q ^ n * t ^ 1 = t + (1 - t) * q ^ n
  ring

theorem partitionCandidateEigenvalue_conjugate_indiscrete (n : ℕ) :
    partitionCandidateEigenvalue (Nat.Partition.indiscrete n).conjugate = parameterCompleteEigenvalue 1 n := by
  rw [partitionCandidateEigenvalue, partitionDiagram_conjugate_indiscrete, diagramCandidateEigenvalue_rectangle]
  change q ^ 1 + t ^ n - q ^ 1 * t ^ n = q + (1 - q) * t ^ n
  ring

theorem D0_parameterComplete_row_candidate (n : ℕ) :
    D0 (parameterComplete 0 n) =
      partitionCandidateEigenvalue (Nat.Partition.indiscrete n) • parameterComplete 0 n := by
  rw [partitionCandidateEigenvalue_indiscrete, D0_parameterComplete]

theorem D0_parameterComplete_column_candidate (n : ℕ) :
    D0 (parameterComplete 1 n) =
      partitionCandidateEigenvalue (Nat.Partition.indiscrete n).conjugate • parameterComplete 1 n := by
  rw [partitionCandidateEigenvalue_conjugate_indiscrete, D0_parameterComplete]

end LeanSF.CoefficientField
