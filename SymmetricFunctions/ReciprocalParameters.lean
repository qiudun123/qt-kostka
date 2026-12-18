module

public import SymmetricFunctions.DiagramCandidatePolynomial
public import SymmetricFunctions.DiagramWeightRows
public import SymmetricFunctions.LaurentRowSpectrum

/-! A legitimate polynomial-level q=T^-1, t=T specialization, with actual candidate spectral values identified and separated in the Laurent polynomial domain. -/

@[expose] public section

namespace LeanSF.CoefficientField

noncomputable def reciprocalParameterMap : ParameterPolynomial →ₐ[ℚ] LaurentPolynomial ℚ :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then LaurentPolynomial.T (-1) else LaurentPolynomial.T 1)

@[simp] theorem reciprocalParameterMap_X_zero :
    reciprocalParameterMap (MvPolynomial.X (0 : Fin 2)) = LaurentPolynomial.T (-1) := by
  simp [reciprocalParameterMap]

@[simp] theorem reciprocalParameterMap_X_one :
    reciprocalParameterMap (MvPolynomial.X (1 : Fin 2)) = LaurentPolynomial.T 1 := by
  simp [reciprocalParameterMap]

theorem reciprocalParameterMap_diagramB (D : YoungDiagram) :
    reciprocalParameterMap (diagramBPolynomial D) =
      diagramWeightSum (LaurentPolynomial ℚ) (LaurentPolynomial.T (-1)) (LaurentPolynomial.T 1) D := by
  simp only [diagramBPolynomial, map_sum, cellParameterMonomial_eq_powers, map_mul, map_pow,
    reciprocalParameterMap_X_zero, reciprocalParameterMap_X_one, diagramWeightSum]

theorem reciprocalParameterMap_candidate_rows (D : YoungDiagram) (N : ℕ) (hN : D.colLen 0 ≤ N) :
    reciprocalParameterMap (diagramCandidatePolynomial D) =
      LaurentPolynomial.T (N : ℤ) + (1 - LaurentPolynomial.T 1) *
        ∑ i ∈ Finset.range N, LaurentPolynomial.T ((i : ℤ) - (D.rowLen i : ℤ)) := by
  rw [diagramCandidatePolynomial]
  simp only [map_sub, map_one, map_mul, reciprocalParameterMap_X_zero,
    reciprocalParameterMap_X_one, reciprocalParameterMap_diagramB]
  rw [diagramWeightCandidate_rows (LaurentPolynomial ℚ) (LaurentPolynomial.T (-1))
    (LaurentPolynomial.T 1) D N hN]
  simp only [LaurentPolynomial.T_pow, mul_one, mul_neg_one, ← LaurentPolynomial.T_add, sub_eq_add_neg]

theorem reciprocalParameterMap_partition_row {n : ℕ} (μ : Nat.Partition n)
    (N : ℕ) (hN : partitionLength μ ≤ N) :
    reciprocalParameterMap (partitionCandidatePolynomial μ) = laurentRowSpectrum ℚ μ N := by
  rw [partitionCandidatePolynomial, reciprocalParameterMap_candidate_rows (YoungDiagram.ofPartition μ) N hN]
  change LaurentPolynomial.T (N : ℤ) + (1 - LaurentPolynomial.T 1) *
      (∑ i ∈ Finset.range N, LaurentPolynomial.T ((i : ℤ) - (partitionPaddedRow μ i : ℤ))) =
    LaurentPolynomial.T (N : ℤ) + (1 - LaurentPolynomial.T 1) *
      ∑ i : Fin N, LaurentPolynomial.T ((i.val : ℤ) - (partitionPaddedRow μ i.val : ℤ))
  rw [Fin.sum_univ_eq_sum_range (fun i => LaurentPolynomial.T ((i : ℤ) - (partitionPaddedRow μ i : ℤ))) N]

theorem reciprocalParameterMap_partition_injective (n : ℕ) :
    Function.Injective (fun μ : Nat.Partition n => reciprocalParameterMap (partitionCandidatePolynomial μ)) := by
  intro μ ν h
  change reciprocalParameterMap (partitionCandidatePolynomial μ) =
    reciprocalParameterMap (partitionCandidatePolynomial ν) at h
  let N := max (partitionLength μ) (partitionLength ν)
  have hμ : partitionLength μ ≤ N := le_max_left _ _
  have hν : partitionLength ν ≤ N := le_max_right _ _
  rw [reciprocalParameterMap_partition_row μ N hμ, reciprocalParameterMap_partition_row ν N hν] at h
  exact laurentRowSpectrum_eq_imp ℚ μ ν hμ hν h

theorem reciprocalParameterMap_relation :
    reciprocalParameterMap ((MvPolynomial.X (0 : Fin 2)) * MvPolynomial.X 1 - 1) = 0 := by
  rw [map_sub, map_mul, reciprocalParameterMap_X_zero, reciprocalParameterMap_X_one,
    ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, map_one, sub_self]

end LeanSF.CoefficientField
