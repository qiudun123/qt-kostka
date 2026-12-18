module

public import Mathlib.RingTheory.PowerSeries.Basic

/-! The formal Euler operator z d/dz, with coefficientwise proofs over semirings. -/

@[expose] public section

namespace LeanSF.PowerSeriesEuler

noncomputable def euler {A : Type*} [CommSemiring A] (f : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk (fun n => (n : A) * PowerSeries.coeff n f)

@[simp] theorem coeff_euler {A : Type*} [CommSemiring A] (f : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (euler f) = (n : A) * PowerSeries.coeff n f := PowerSeries.coeff_mk _ _

@[simp] theorem euler_one {A : Type*} [CommSemiring A] : euler (1 : PowerSeries A) = 0 := by
  apply PowerSeries.ext
  intro n
  cases n <;> simp [coeff_euler]

theorem euler_mul {A : Type*} [CommSemiring A] (f g : PowerSeries A) :
    euler (f * g) = euler f * g + f * euler g := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_euler, PowerSeries.coeff_mul, map_add]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.mem_antidiagonal.mp ha, Nat.cast_add]
  ring

theorem euler_map {A B : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (f : PowerSeries A) :
    euler (PowerSeries.map φ f) = PowerSeries.map φ (euler f) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_euler, PowerSeries.coeff_map, map_mul, map_natCast]

theorem euler_rescale {A : Type*} [CommSemiring A] (r : A) (f : PowerSeries A) :
    euler (PowerSeries.rescale r f) = PowerSeries.rescale r (euler f) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_euler, PowerSeries.coeff_rescale]
  exact mul_left_comm _ _ _

theorem euler_neg {A : Type*} [CommRing A] (f : PowerSeries A) : euler (-f) = -euler f := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_euler, map_neg, mul_neg]

end LeanSF.PowerSeriesEuler
