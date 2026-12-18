module

public import SymmetricFunctions.Omega
public import SymmetricFunctions.NewtonConvolution

/-! The integral power-sum formula for omega, proved from Newton generating series. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem map_omegaHom_powerSumSeries (R : Type*) [CommRing R] :
    PowerSeries.map (omegaHom R).toRingHom (powerSumSeries R) =
      -PowerSeries.rescale (-1) (powerSumSeries R) := by
  have hm := congrArg (PowerSeries.map (omegaHom R).toRingHom) (elementarySeries_powerSumSeries R)
  rw [map_mul, map_neg, map_omegaHom_signedElementarySeries,
    ← PowerSeriesEuler.euler_map, map_omegaHom_signedElementarySeries] at hm
  have hh := congrArg (PowerSeries.rescale (-1)) (euler_completeSeries R)
  rw [map_mul, ← PowerSeriesEuler.euler_rescale] at hh
  rw [hh, ← mul_neg] at hm
  have he : elementarySeries R * PowerSeries.rescale (-1) (completeSeries R) = 1 := by
    rw [mul_comm]
    exact completeSeries_elementarySeries R
  have hc := congrArg (fun f => elementarySeries R * f) hm
  simpa only [← mul_assoc, he, one_mul] using hc

theorem omega_powerSumAux (R : Type*) [CommRing R] (n : ℕ) :
    omega R (powerSumAux R n) = (-1) ^ (n + 1) * powerSumAux R n := by
  have h := congrArg (PowerSeries.coeff n) (map_omegaHom_powerSumSeries R)
  simp only [PowerSeries.coeff_map, powerSumSeries, PowerSeries.coeff_mk,
    map_neg, PowerSeries.coeff_rescale] at h
  change omegaHom R (powerSumAux R n) = -((-1) ^ n * powerSumAux R n) at h
  change omegaHom R (powerSumAux R n) = _
  rw [h, pow_succ]
  ring

theorem omega_powerSum (R : Type*) [CommRing R] (n : ℕ+) :
    omega R (powerSum R n) = (-1 : R) ^ ((n : ℕ) - 1) • powerSum R n := by
  change omega R (powerSumAux R n) = (-1 : R) ^ ((n : ℕ) - 1) • powerSumAux R n
  rw [omega_powerSumAux]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]
  have hn : (n : ℕ) + 1 = (n : ℕ) - 1 + 2 := by
    exact (congrArg (fun k : ℕ => k + 1) (Nat.sub_add_cancel n.property)).symm
  have hs : (-1 : SymmetricFunction R) ^ ((n : ℕ) + 1) = (-1) ^ ((n : ℕ) - 1) := by
    rw [hn, pow_add]
    ring
  rw [hs]

end LeanSF.SymmetricFunction
