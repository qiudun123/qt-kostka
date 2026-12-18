module

public import SymmetricFunctions.CoordinateMacdonaldMatrix
public import SymmetricFunctions.KernelEvaluation
public import SymmetricFunctions.IndependentMacdonaldKernel
public import SymmetricFunctions.IndependentPolynomialEvaluation

/-! The actual finite Macdonald difference operator on monomial symmetric polynomials is the transpose of the actual D0 matrix. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel

variable (σ : Type*) [Fintype σ] [DecidableEq σ]

noncomputable def finiteMacdonaldDifference (i : Fin 2) :
    MvPolynomial σ RationalFunction →ₗ[RationalFunction] IndependentVariableField σ :=
  (algebraMap RationalFunction (IndependentVariableField σ) (parameter i.rev)) ^ Fintype.card σ •
      (MvPolynomial.aeval (independentNode RationalFunction)).toLinearMap +
    ∑ j : σ, ((1 - algebraMap RationalFunction (IndependentVariableField σ) (parameter i.rev)) *
      differenceWeight Finset.univ (independentNode RationalFunction)
        (algebraMap RationalFunction (IndependentVariableField σ) (parameter i.rev)) j) •
      (MvPolynomial.aeval (Function.update (independentNode RationalFunction) j
        (algebraMap RationalFunction (IndependentVariableField σ) (parameter i) *
          independentNode RationalFunction j))).toLinearMap

theorem finiteMacdonaldDifference_apply (i : Fin 2) (P : MvPolynomial σ RationalFunction) :
    finiteMacdonaldDifference σ i P =
      (algebraMap RationalFunction (IndependentVariableField σ) (parameter i.rev)) ^ Fintype.card σ *
        MvPolynomial.aeval (independentNode RationalFunction) P +
      ∑ j : σ, ((1 - algebraMap RationalFunction (IndependentVariableField σ) (parameter i.rev)) *
        differenceWeight Finset.univ (independentNode RationalFunction)
          (algebraMap RationalFunction (IndependentVariableField σ) (parameter i.rev)) j) *
        MvPolynomial.aeval (Function.update (independentNode RationalFunction) j
          (algebraMap RationalFunction (IndependentVariableField σ) (parameter i) *
            independentNode RationalFunction j)) P := by
  simp only [finiteMacdonaldDifference, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, AlgHom.toLinearMap_apply, smul_eq_mul]

theorem finiteMacdonaldDifference_msymm (i : Fin 2) {n : ℕ} (μ : Nat.Partition n) :
    finiteMacdonaldDifference σ i (MvPolynomial.msymm σ RationalFunction μ) =
      ∑ ν : Nat.Partition n,
        algebraMap RationalFunction (IndependentVariableField σ) (macdonaldDParameterMatrix i 0 n μ ν) *
          MvPolynomial.aeval (independentNode RationalFunction) (MvPolynomial.msymm σ RationalFunction ν) := by
  have h := congrArg
    (fun F : PowerSeries (SymmetricFunction (IndependentVariableField σ)) =>
      (PowerSeries.coeff n F).coeff (partitionExponent μ))
    (embedded_coordinateD0_kernel i (Finset.univ : Finset σ))
  simp only [PowerSeries.coeff_map, map_add, map_sum, PowerSeries.coeff_C_mul,
    MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_sum, Finset.card_univ] at h
  change (kernelCoefficientEmbedding RationalFunction σ
    (PowerSeries.coeff n (parameterCoordinateDSeries i 0
      (elementaryKernel (Finset.univ : Finset σ))))).coeff (partitionExponent μ) = _ at h
  rw [kernelCoefficientEmbedding_coeff,
    parameterCoordinateD_kernel_matrix σ i 0 n μ] at h
  simp only [map_sum, map_mul, MvPolynomial.aeval_C] at h
  have hc (u : σ → IndependentVariableField σ) :
      (PowerSeries.coeff n (scalarElementaryKernel (IndependentVariableField σ)
        (Finset.univ : Finset σ) u)).coeff (partitionExponent μ) =
        MvPolynomial.aeval u (MvPolynomial.msymm σ RationalFunction μ) :=
    scalarElementaryKernel_partitionCoefficient RationalFunction (IndependentVariableField σ) u μ
  change _ = _ * (PowerSeries.coeff n (scalarElementaryKernel (IndependentVariableField σ)
    (Finset.univ : Finset σ) (independentNode RationalFunction))).coeff (partitionExponent μ) + _ at h
  simp only [hc] at h
  rw [finiteMacdonaldDifference_apply]
  exact h.symm

theorem finiteMacdonaldDifference_msymm_polynomial (i : Fin 2) {n : ℕ} (μ : Nat.Partition n) :
    finiteMacdonaldDifference σ i (MvPolynomial.msymm σ RationalFunction μ) =
      MvPolynomial.aeval (independentNode RationalFunction)
        (∑ ν : Nat.Partition n, MvPolynomial.C (macdonaldDParameterMatrix i 0 n μ ν) *
          MvPolynomial.msymm σ RationalFunction ν) := by
  rw [finiteMacdonaldDifference_msymm]
  simp only [map_sum, map_mul, MvPolynomial.aeval_C]

end LeanSF.CoefficientField
