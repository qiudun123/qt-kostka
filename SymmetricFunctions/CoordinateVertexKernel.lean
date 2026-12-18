module

public import SymmetricFunctions.CoordinateLaurentHom
public import SymmetricFunctions.ParameterFiniteKernel

/-! Outer homogeneous power series with inner Laurent coefficients represent the actual conjugated modes. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction PowerSeriesFactor

variable {ι : Type*}

noncomputable def coordinateLaurentKernel (i : Fin 2) (s : Finset ι) :
    PowerSeries (MvPolynomial ι (LaurentSeries Symmetric)) :=
  finiteKernel (PowerSeries.map (parameterCoordinateLaurent i).toRingHom (elementarySeries RationalFunction)) s

theorem coordinateLaurentKernel_eq_map (i : Fin 2) (s : Finset ι) :
    coordinateLaurentKernel i s =
      PowerSeries.map (MvPolynomial.map (parameterCoordinateLaurent i).toRingHom) (elementaryKernel s) := by
  unfold coordinateLaurentKernel elementaryKernel
  rw [finiteKernel_map (A := Symmetric) (B := LaurentSeries Symmetric)]

noncomputable def coordinateVertexKernel (i : Fin 2) (s : Finset ι) :
    PowerSeries (MvPolynomial ι (LaurentSeries Symmetric)) :=
  coordinateLaurentKernel i s * PowerSeries.C (MvPolynomial.C
    ((PowerSeries.map (parameterCompleteCoordinates i).toAlgHom.toRingHom
      (vertexExteriorSeries RationalFunction)) : LaurentSeries Symmetric))

noncomputable def parameterCoordinateDSeries (i : Fin 2) (k : ℤ) :
    PowerSeries (MvPolynomial ι Symmetric) →ₗ[RationalFunction] PowerSeries (MvPolynomial ι Symmetric) :=
  powerSeriesLinearExtension (mvPolynomialLinearExtension (parameterCoordinateD i k))

theorem coordinateVertexKernel_coefficient (i : Fin 2) (s : Finset ι) (n : ℕ) (d : ι →₀ ℕ) (k : ℤ) :
    ((PowerSeries.coeff n (coordinateVertexKernel i s)).coeff d).coeff k =
      (PowerSeries.coeff n (parameterCoordinateDSeries i k (elementaryKernel s))).coeff d := by
  rw [coordinateVertexKernel, PowerSeries.coeff_mul_C, coordinateLaurentKernel_eq_map,
    PowerSeries.coeff_map]
  rw [mul_comm _ (MvPolynomial.C _), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  rw [parameterCoordinateDSeries, coeff_powerSeriesLinearExtension, coeff_mvPolynomialLinearExtension]
  rw [mul_comm]
  exact (parameterCoordinateD_laurent i k ((PowerSeries.coeff n (elementaryKernel s)).coeff d)).symm

end LeanSF.CoefficientField
