module

public import SymmetricFunctions.PowerSeriesFiniteKernel
public import SymmetricFunctions.ParameterCoordinateGenerating
public import SymmetricFunctions.ParameterCoordinateSeries
public import SymmetricFunctions.MacdonaldDCoefficientExtension

/-! Concrete finite independent-variable kernels for actual coordinate M-addition and the exterior series. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction PowerSeriesFactor

variable {ι : Type*}

noncomputable def elementaryKernel (s : Finset ι) : PowerSeries (MvPolynomial ι Symmetric) :=
  finiteKernel (elementarySeries RationalFunction) s

theorem parameterCoordinateAddM_finiteKernel (i : Fin 2) (s : Finset ι) :
    linearFactors (Polynomial.X : Polynomial Symmetric) s *
        PowerSeries.map (MvPolynomial.map (parameterCoordinateAddM i).toRingHom) (elementaryKernel s) =
      linearFactors (parameter i.rev • (Polynomial.X : Polynomial Symmetric)) s *
        PowerSeries.map (MvPolynomial.map (Polynomial.C : Symmetric →+* Polynomial Symmetric))
          (elementaryKernel s) := by
  unfold elementaryKernel
  rw [finiteKernel_map (A := Symmetric) (B := Polynomial Symmetric),
    finiteKernel_map (A := Symmetric) (B := Polynomial Symmetric)]
  exact finiteKernel_linear_factors (A := Polynomial Symmetric)
    (PowerSeries.map (parameterCoordinateAddM i).toRingHom (elementarySeries RationalFunction))
    (PowerSeries.map (Polynomial.C : Symmetric →+* Polynomial Symmetric) (elementarySeries RationalFunction))
    (Polynomial.X : Polynomial Symmetric) (parameter i.rev • (Polynomial.X : Polynomial Symmetric))
    s (parameterCoordinateAddM_elementarySeries_factor i)

theorem parameterExterior_finiteKernel (i : Fin 2) (s : Finset ι) :
    finiteKernel (PowerSeries.map (parameterCompleteCoordinates i).toAlgHom.toRingHom
        (vertexExteriorSeries RationalFunction)) s * elementaryKernel s =
      PowerSeries.rescale (MvPolynomial.C (MvPolynomial.C (parameter i))) (elementaryKernel s) := by
  rw [elementaryKernel, ← finiteKernel_mul,
    map_parameterCompleteCoordinates_vertexExterior_mul_elementary, finiteKernel_rescale]

end LeanSF.CoefficientField
