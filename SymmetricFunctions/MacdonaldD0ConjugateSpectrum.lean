module

public import SymmetricFunctions.DiagramWeightRows
public import SymmetricFunctions.MacdonaldD0Diagonal

/-! The t-oriented actual diagonal is the q-oriented Young-diagram value of the conjugate partition, proved by real diagram transpose and row sums. -/

@[expose] public section

namespace LeanSF.CoefficientField

theorem diagramCandidateEigenvalue_transpose_rows (D : YoungDiagram) (N : ℕ)
    (hN : D.colLen 0 ≤ N) :
    diagramCandidateEigenvalue D.transpose =
      q ^ N + (1 - q) * ∑ i ∈ Finset.range N, q ^ i * t ^ D.rowLen i := by
  calc
    diagramCandidateEigenvalue D.transpose =
        1 - (1 - t) * (1 - q) * diagramWeightSum RationalFunction t q D := by
      rw [diagramCandidateEigenvalue, diagramB_eq_sum]
      change 1 - M * diagramWeightSum RationalFunction q t D.transpose = _
      rw [diagramWeightSum_transpose]
      unfold M
      ring
    _ = _ := diagramWeightCandidate_rows RationalFunction t q D N hN

theorem partitionCandidateEigenvalue_conjugate_rows {n : ℕ} (μ : Nat.Partition n)
    (N : ℕ) (hN : partitionLength μ ≤ N) :
    partitionCandidateEigenvalue μ.conjugate =
      q ^ N + (1 - q) * ∑ i ∈ Finset.range N, q ^ i * t ^ partitionPaddedRow μ i := by
  change diagramCandidateEigenvalue (YoungDiagram.ofPartition μ.conjugate) = _
  simp only [Nat.Partition.conjugate, YoungDiagram.ofPartition_toPartition]
  exact diagramCandidateEigenvalue_transpose_rows (YoungDiagram.ofPartition μ) N hN

theorem macdonaldDParameterMatrix_one_diagonal (n : ℕ) (μ : Nat.Partition n) :
    macdonaldDParameterMatrix (1 : Fin 2) 0 n μ μ = partitionCandidateEigenvalue μ.conjugate := by
  rw [macdonaldDParameterMatrix_diagonal_row,
    partitionCandidateEigenvalue_conjugate_rows μ (partitionLength μ) le_rfl]
  change q ^ partitionLength μ + (1 - q) *
    ∑ j : Fin (partitionLength μ), q ^ j.val * t ^ partitionPaddedRow μ j.val = _
  rw [Fin.sum_univ_eq_sum_range (fun j => q ^ j * t ^ partitionPaddedRow μ j) (partitionLength μ)]

theorem macdonaldDParameterMatrix_one_diagonal_injective (n : ℕ) :
    Function.Injective (fun μ : Nat.Partition n => macdonaldDParameterMatrix (1 : Fin 2) 0 n μ μ) := by
  intro μ ν h
  have hc := partitionCandidateEigenvalue_injective n
    ((macdonaldDParameterMatrix_one_diagonal n μ).symm.trans
      (h.trans (macdonaldDParameterMatrix_one_diagonal n ν)))
  have hh := congrArg Nat.Partition.conjugate hc
  simpa only [Nat.Partition.conjugate_conjugate] using hh

end LeanSF.CoefficientField
