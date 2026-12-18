module

public import SymmetricFunctions.DiagramSpectralData

/-! Polynomial preimages of the actual Young-diagram D0 eigenvalues, before passage to Q(q,t). -/

@[expose] public section

namespace LeanSF.CoefficientField

noncomputable def diagramCandidatePolynomial (D : YoungDiagram) : ParameterPolynomial :=
  1 - (1 - MvPolynomial.X 0) * (1 - MvPolynomial.X 1) * diagramBPolynomial D

theorem polynomialEmbedding_diagramCandidatePolynomial (D : YoungDiagram) :
    algebraMap ParameterPolynomial RationalFunction (diagramCandidatePolynomial D) =
      diagramCandidateEigenvalue D := by
  simp only [diagramCandidatePolynomial, map_sub, map_one, map_mul,
    diagramCandidateEigenvalue, M, diagramB, q, t, parameter]

noncomputable def partitionCandidatePolynomial {n : ℕ} (μ : Nat.Partition n) : ParameterPolynomial :=
  diagramCandidatePolynomial (YoungDiagram.ofPartition μ)

theorem polynomialEmbedding_partitionCandidatePolynomial {n : ℕ} (μ : Nat.Partition n) :
    algebraMap ParameterPolynomial RationalFunction (partitionCandidatePolynomial μ) =
      partitionCandidateEigenvalue μ :=
  polynomialEmbedding_diagramCandidatePolynomial (YoungDiagram.ofPartition μ)

end LeanSF.CoefficientField
