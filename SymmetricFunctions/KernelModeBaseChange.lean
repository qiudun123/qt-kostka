module

public import SymmetricFunctions.KernelLinearEmbedding
public import SymmetricFunctions.MacdonaldBaseChange
public import SymmetricFunctions.MacdonaldDCoefficientExtension
public import SymmetricFunctions.CoordinateVertexKernel

/-! The actual independent-variable kernel embedding intertwines every Macdonald and coordinate D mode. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel

variable (ι : Type*)

theorem kernelCoefficientEmbedding_macdonaldD (k : ℤ) (P : MvPolynomial ι Symmetric) :
    kernelCoefficientEmbedding RationalFunction ι (macdonaldDPolynomial k P) =
      macdonaldDOver (FractionRing (MvPolynomial ι RationalFunction)) k
        (kernelCoefficientEmbedding RationalFunction ι P) :=
  kernelCoefficientEmbedding_linear RationalFunction ι (macdonaldD k)
    (macdonaldDOver (FractionRing (MvPolynomial ι RationalFunction)) k)
    (coefficientBaseChange_macdonaldD _ k) P

theorem kernelCoefficientEmbedding_parameterCoordinateD (i : Fin 2) (k : ℤ) (P : MvPolynomial ι Symmetric) :
    kernelCoefficientEmbedding RationalFunction ι (mvPolynomialLinearExtension (parameterCoordinateD i k) P) =
      parameterCoordinateDOver (FractionRing (MvPolynomial ι RationalFunction)) i k
        (kernelCoefficientEmbedding RationalFunction ι P) :=
  kernelCoefficientEmbedding_linear RationalFunction ι (parameterCoordinateD i k)
    (parameterCoordinateDOver (FractionRing (MvPolynomial ι RationalFunction)) i k)
    (coefficientBaseChange_parameterCoordinateD _ i k) P

theorem kernelCoefficientEmbedding_macdonaldDKernelSeries (k : ℤ) (F : PowerSeries (MvPolynomial ι Symmetric)) :
    PowerSeries.map (kernelCoefficientEmbedding RationalFunction ι).toRingHom (macdonaldDKernelSeries k F) =
      powerSeriesLinearExtension (macdonaldDOver (FractionRing (MvPolynomial ι RationalFunction)) k)
        (PowerSeries.map (kernelCoefficientEmbedding RationalFunction ι).toRingHom F) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, coeff_powerSeriesLinearExtension, PowerSeries.coeff_map,
    macdonaldDKernelSeries, coeff_powerSeriesLinearExtension]
  exact kernelCoefficientEmbedding_macdonaldD ι k (PowerSeries.coeff n F)

theorem kernelCoefficientEmbedding_parameterCoordinateDSeries (i : Fin 2) (k : ℤ)
    (F : PowerSeries (MvPolynomial ι Symmetric)) :
    PowerSeries.map (kernelCoefficientEmbedding RationalFunction ι).toRingHom (parameterCoordinateDSeries i k F) =
      powerSeriesLinearExtension (parameterCoordinateDOver (FractionRing (MvPolynomial ι RationalFunction)) i k)
        (PowerSeries.map (kernelCoefficientEmbedding RationalFunction ι).toRingHom F) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, coeff_powerSeriesLinearExtension, PowerSeries.coeff_map,
    parameterCoordinateDSeries, coeff_powerSeriesLinearExtension]
  exact kernelCoefficientEmbedding_parameterCoordinateD ι i k (PowerSeries.coeff n F)

end LeanSF.CoefficientField
