module

public import Mathlib.RingTheory.PowerSeries.WellKnown

/-! Actual geometric series units obtained by rescaling mathlib's inverse of 1-X. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {A : Type*} [CommRing A]

noncomputable def geometricUnit (a : A) : (PowerSeries A)ˣ :=
  Units.map (PowerSeries.rescale a).toMonoidHom (PowerSeries.invOneSubPow A 1)

@[simp] theorem coeff_geometricUnit (a : A) (n : ℕ) :
    PowerSeries.coeff n (geometricUnit a : PowerSeries A) = a ^ n := by
  simp [geometricUnit, PowerSeries.invOneSubPow, PowerSeries.coeff_rescale]

theorem geometricUnit_inv (a : A) :
    (geometricUnit a).inv = 1 - PowerSeries.C a * PowerSeries.X := by
  change PowerSeries.rescale a (PowerSeries.invOneSubPow A 1).inv = _
  rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
  simp [PowerSeries.rescale_X]

theorem geometric_factor_mul (a : A) :
    (1 - PowerSeries.C a * PowerSeries.X) * (geometricUnit a : PowerSeries A) = 1 := by
  rw [← geometricUnit_inv]
  exact (geometricUnit a).inv_val

end LeanSF.FiniteKernel
