module

public import SymmetricFunctions.Complete
public import Mathlib.RingTheory.PowerSeries.Basic

/-! Elementary and complete generating series in a separate formal variable. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def elementarySeries (R : Type*) [CommRing R] : PowerSeries (SymmetricFunction R) :=
  PowerSeries.mk (elementary R)

noncomputable def completeSeries (R : Type*) [CommRing R] : PowerSeries (SymmetricFunction R) :=
  PowerSeries.mk (complete R)

theorem elementarySeries_completeSeries (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1) (elementarySeries R) * completeSeries R = 1 := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_rescale, elementarySeries, completeSeries,
    PowerSeries.coeff_mk, PowerSeries.coeff_one]
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one,
    mul_assoc] using elementary_complete_convolution R n

theorem completeSeries_elementarySeries (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1) (completeSeries R) * elementarySeries R = 1 := by
  have h := congrArg (PowerSeries.rescale (-1)) (elementarySeries_completeSeries R)
  simp only [map_mul, map_one, PowerSeries.rescale_rescale, neg_mul_neg, one_mul,
    PowerSeries.rescale_one, RingHom.id_apply] at h
  simpa only [mul_comm] using h

end LeanSF.SymmetricFunction
