module

public import SymmetricFunctions.InversePolynomialHom
public import SymmetricFunctions.PowerSeriesFiniteKernel

/-! Transporting a genuine polynomial-variable generating factor to an inverse Laurent variable. -/

@[expose] public section

namespace LeanSF.PowerSeriesFactor

theorem inverse_variable_factor (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (F G : PowerSeries (Polynomial A)) (b : R)
    (h : (1 - PowerSeries.C (Polynomial.X : Polynomial A) * PowerSeries.X) * F =
      (1 - PowerSeries.C (b • (Polynomial.X : Polynomial A)) * PowerSeries.X) * G) :
    (1 - PowerSeries.C (HahnSeries.single (-1 : ℤ) (1 : A)) * PowerSeries.X) *
        PowerSeries.map (polynomialAtInverseAlgHomOver R A).toRingHom F =
      (1 - PowerSeries.C (HahnSeries.single (-1 : ℤ) (algebraMap R A b)) * PowerSeries.X) *
        PowerSeries.map (polynomialAtInverseAlgHomOver R A).toRingHom G := by
  let φ := polynomialAtInverseAlgHomOver R A
  have hX : φ.toRingHom Polynomial.X = HahnSeries.single (-1 : ℤ) (1 : A) := by
    change φ Polynomial.X = _
    rw [polynomialAtInverseAlgHomOver_apply, polynomialAtInverse_X]
  have hb : φ.toRingHom (b • (Polynomial.X : Polynomial A)) =
      HahnSeries.single (-1 : ℤ) (algebraMap R A b) := by
    change φ (b • (Polynomial.X : Polynomial A)) = _
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, algebraMap_laurent,
      (show φ Polynomial.X = HahnSeries.single (-1 : ℤ) (1 : A) from hX)]
    change HahnSeries.single (0 : ℤ) (algebraMap R A b) * HahnSeries.single (-1 : ℤ) 1 = _
    rw [HahnSeries.single_mul_single, zero_add, mul_one]
  have ht := map_rescale_linear_factor (A := Polynomial A) (B := LaurentSeries A)
    φ.toRingHom 1 F G Polynomial.X (b • Polynomial.X) h
  simp only [one_mul, PowerSeries.rescale_one, RingHom.id_apply] at ht
  rw [hX, hb] at ht
  exact ht

end LeanSF.PowerSeriesFactor
