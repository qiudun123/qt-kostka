module

public import SymmetricFunctions.NewtonConvolution
public import SymmetricFunctions.PowerSeriesDifferential
public import SymmetricFunctions.PowerEvaluationInto

/-! Complete generating functions turn the addition of power alphabets into multiplication. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def powerEvaluationSum (R A : Type*) [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] (φ ψ : SymmetricFunction R →ₐ[R] A) :
    SymmetricFunction R →ₐ[R] A :=
  powerEvaluationInto R A (fun k => φ (powerSum R k) + ψ (powerSum R k))

@[simp] theorem powerEvaluationSum_powerSum (R A : Type*) [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] (φ ψ : SymmetricFunction R →ₐ[R] A) (k : ℕ+) :
    powerEvaluationSum R A φ ψ (powerSum R k) = φ (powerSum R k) + ψ (powerSum R k) :=
  powerEvaluationInto_powerSum R A _ k

theorem powerSumSeries_powerEvaluationSum (R A : Type*) [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] (φ ψ : SymmetricFunction R →ₐ[R] A) :
    PowerSeries.map (powerEvaluationSum R A φ ψ).toRingHom (powerSumSeries R) =
      PowerSeries.map φ.toRingHom (powerSumSeries R) + PowerSeries.map ψ.toRingHom (powerSumSeries R) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, powerSumSeries, PowerSeries.coeff_mk, map_add]
  cases n with
  | zero => simp only [powerSumAux_zero, map_zero, zero_add]
  | succ n =>
    exact powerEvaluationSum_powerSum R A φ ψ ⟨n + 1, Nat.succ_pos n⟩

theorem completeSeries_powerEvaluationSum (R A : Type*) [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] [Algebra ℚ A] (φ ψ : SymmetricFunction R →ₐ[R] A) :
    PowerSeries.map (powerEvaluationSum R A φ ψ).toRingHom (completeSeries R) =
      PowerSeries.map φ.toRingHom (completeSeries R) * PowerSeries.map ψ.toRingHom (completeSeries R) := by
  apply PowerSeriesEuler.eq_of_euler_eq_mul
    (PowerSeries.map φ.toRingHom (powerSumSeries R) + PowerSeries.map ψ.toRingHom (powerSumSeries R))
  · simp only [map_add, PowerSeries.coeff_map, powerSumSeries, PowerSeries.coeff_mk,
      powerSumAux_zero, map_zero, zero_add]
  · rw [PowerSeriesEuler.euler_map, euler_completeSeries, map_mul, powerSumSeries_powerEvaluationSum]
  · rw [PowerSeriesEuler.euler_mul, PowerSeriesEuler.euler_map, PowerSeriesEuler.euler_map,
      euler_completeSeries, map_mul, map_mul]
    ring
  · simp [completeSeries, PowerSeries.coeff_mul]

theorem complete_powerEvaluationSum (R A : Type*) [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] [Algebra ℚ A] (φ ψ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    powerEvaluationSum R A φ ψ (complete R n) =
      ∑ a ∈ Finset.antidiagonal n, φ (complete R a.1) * ψ (complete R a.2) := by
  have h := congrArg (PowerSeries.coeff n) (completeSeries_powerEvaluationSum R A φ ψ)
  have hcoe (f : SymmetricFunction R →ₐ[R] A) (x : SymmetricFunction R) : f.toRingHom x = f x := rfl
  simpa only [PowerSeries.coeff_map, PowerSeries.coeff_mul, completeSeries,
    PowerSeries.coeff_mk, hcoe] using h

end LeanSF.SymmetricFunction
