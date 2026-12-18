module

public import SymmetricFunctions.ElementaryKernelExpansion
public import SymmetricFunctions.CoordinateVertexKernel
public import SymmetricFunctions.MacdonaldDMatrices

/-! Extracting actual elementary-kernel coefficients gives the transpose of the actual divided-complete D-mode matrix. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction PowerSeriesFactor

theorem parameterCompleteCoordinates_symm_elementaryProduct (i : Fin 2) {n : ℕ}
    (ν : Nat.Partition n) :
    (parameterCompleteCoordinates i).symm (elementaryProduct RationalFunction ν) =
      parameterCompleteProduct i ν := by
  apply (parameterCompleteCoordinates i).injective
  rw [AlgEquiv.apply_symm_apply, parameterCompleteCoordinates_product, elementaryProduct_eq_monomial]

theorem parameterCoordinateD_elementaryProduct (i : Fin 2) (k : ℤ) {n : ℕ}
    (ν : Nat.Partition n) :
    parameterCoordinateD i k (elementaryProduct RationalFunction ν) =
      parameterCompleteCoordinates i (macdonaldD k (parameterCompleteProduct i ν)) := by
  change parameterCompleteCoordinates i
    (macdonaldD k ((parameterCompleteCoordinates i).symm (elementaryProduct RationalFunction ν))) = _
  rw [parameterCompleteCoordinates_symm_elementaryProduct]

theorem parameterCoordinateD_elementaryProduct_coeff (i : Fin 2) (k : ℤ) (n : ℕ)
    (μ : Nat.Partition ((n : ℤ) + k).toNat) (ν : Nat.Partition n) :
    (parameterCoordinateD i k (elementaryProduct RationalFunction ν)).coeff (partitionExponent μ) =
      macdonaldDParameterMatrix i k n μ ν := by
  rw [parameterCoordinateD_elementaryProduct, macdonaldDParameterMatrix_apply_eq_coeff]

theorem parameterCoordinateD_kernel_matrix (σ : Type*) [Fintype σ] [DecidableEq σ]
    (i : Fin 2) (k : ℤ) (n : ℕ) (μ : Nat.Partition ((n : ℤ) + k).toNat) :
    mvPolynomialLinearExtension (MvPolynomial.lcoeff RationalFunction (partitionExponent μ))
        (PowerSeries.coeff n (parameterCoordinateDSeries i k (elementaryKernel (Finset.univ : Finset σ)))) =
      ∑ ν : Nat.Partition n, MvPolynomial.C (macdonaldDParameterMatrix i k n μ ν) *
        MvPolynomial.msymm σ RationalFunction ν := by
  rw [parameterCoordinateDSeries, coeff_powerSeriesLinearExtension]
  change ((mvPolynomialLinearExtension (MvPolynomial.lcoeff RationalFunction (partitionExponent μ))).comp
    (mvPolynomialLinearExtension (parameterCoordinateD i k)))
      (PowerSeries.coeff n (elementaryKernel (Finset.univ : Finset σ))) = _
  rw [← mvPolynomialLinearExtension_comp]
  change mvPolynomialLinearExtension
    ((MvPolynomial.lcoeff RationalFunction (partitionExponent μ)).comp (parameterCoordinateD i k))
      (PowerSeries.coeff n (finiteKernel (elementarySeries RationalFunction) (Finset.univ : Finset σ))) = _
  rw [finiteElementaryKernel_linear_expansion]
  apply Finset.sum_congr rfl
  intro ν _
  congr 1
  · change MvPolynomial.C
      ((parameterCoordinateD i k (elementaryProduct RationalFunction ν)).coeff (partitionExponent μ)) = _
    rw [parameterCoordinateD_elementaryProduct_coeff]
  · change MvPolynomial.map (RingHom.id RationalFunction) (MvPolynomial.msymm σ RationalFunction ν) = _
    rw [MvPolynomial.map_id]

end LeanSF.CoefficientField
