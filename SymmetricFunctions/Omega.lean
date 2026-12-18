module

public import SymmetricFunctions.SymmetricSeries
public import SymmetricFunctions.GradedCoordinates

/-! The integral omega involution, constructed from the elementary/complete inverse identity. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def omegaHom (R : Type*) [CommRing R] : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  MvPolynomial.aeval (fun i => complete R (i + 1))

@[simp] theorem omegaHom_elementary (R : Type*) [CommRing R] (k : ℕ) :
    omegaHom R (elementary R k) = complete R k := by
  cases k with
  | zero => simp only [elementary_zero, map_one, complete_zero]
  | succ k => simp only [elementary_succ, omegaHom, MvPolynomial.aeval_X]

theorem map_omegaHom_elementarySeries (R : Type*) [CommRing R] :
    PowerSeries.map (omegaHom R).toRingHom (elementarySeries R) = completeSeries R := by
  apply PowerSeries.ext
  intro k
  simp only [PowerSeries.coeff_map, elementarySeries, completeSeries, PowerSeries.coeff_mk]
  exact omegaHom_elementary R k

theorem map_omegaHom_signedElementarySeries (R : Type*) [CommRing R] :
    PowerSeries.map (omegaHom R).toRingHom (PowerSeries.rescale (-1) (elementarySeries R)) =
      PowerSeries.rescale (-1) (completeSeries R) := by
  apply PowerSeries.ext
  intro k
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, elementarySeries, completeSeries,
    PowerSeries.coeff_mk]
  change omegaHom R ((-1) ^ k * elementary R k) = (-1) ^ k * complete R k
  rw [map_mul, map_pow, map_neg, map_one, omegaHom_elementary]

theorem map_omegaHom_completeSeries (R : Type*) [CommRing R] :
    PowerSeries.map (omegaHom R).toRingHom (completeSeries R) = elementarySeries R := by
  have h := congrArg (PowerSeries.map (omegaHom R).toRingHom) (elementarySeries_completeSeries R)
  rw [map_mul, map_one, map_omegaHom_signedElementarySeries] at h
  have h' := completeSeries_elementarySeries R
  calc
    PowerSeries.map (omegaHom R).toRingHom (completeSeries R) =
        1 * PowerSeries.map (omegaHom R).toRingHom (completeSeries R) := (one_mul _).symm
    _ = (elementarySeries R * PowerSeries.rescale (-1) (completeSeries R)) *
        PowerSeries.map (omegaHom R).toRingHom (completeSeries R) := by
      rw [mul_comm (elementarySeries R), h']
    _ = elementarySeries R * (PowerSeries.rescale (-1) (completeSeries R) *
        PowerSeries.map (omegaHom R).toRingHom (completeSeries R)) := mul_assoc _ _ _
    _ = elementarySeries R := by rw [h, mul_one]

@[simp] theorem omegaHom_complete (R : Type*) [CommRing R] (k : ℕ) :
    omegaHom R (complete R k) = elementary R k := by
  have h := congrArg (PowerSeries.coeff k) (map_omegaHom_completeSeries R)
  simp only [PowerSeries.coeff_map, completeSeries, elementarySeries, PowerSeries.coeff_mk] at h
  change omegaHom R (complete R k) = elementary R k at h
  exact h

theorem omegaHom_comp_self (R : Type*) [CommRing R] :
    (omegaHom R).comp (omegaHom R) = AlgHom.id R (SymmetricFunction R) := by
  ext i : 1
  change omegaHom R (omegaHom R (elementary R (i + 1))) = elementary R (i + 1)
  rw [omegaHom_elementary, omegaHom_complete]

noncomputable def omega (R : Type*) [CommRing R] : SymmetricFunction R ≃ₐ[R] SymmetricFunction R :=
  AlgEquiv.ofAlgHom (omegaHom R) (omegaHom R) (omegaHom_comp_self R) (omegaHom_comp_self R)

@[simp] theorem omega_elementary (R : Type*) [CommRing R] (k : ℕ) :
    omega R (elementary R k) = complete R k := by
  change omegaHom R (elementary R k) = _
  exact omegaHom_elementary R k

@[simp] theorem omega_complete (R : Type*) [CommRing R] (k : ℕ) :
    omega R (complete R k) = elementary R k := by
  change omegaHom R (complete R k) = _
  exact omegaHom_complete R k

theorem omega_symm (R : Type*) [CommRing R] : (omega R).symm = omega R := by
  apply AlgEquiv.ext
  intro f
  rfl

@[simp] theorem omega_apply_apply (R : Type*) [CommRing R] (f : SymmetricFunction R) :
    omega R (omega R f) = f :=
  DFunLike.congr_fun (omegaHom_comp_self R) f

theorem omega_isHomogeneous (R : Type*) [CommRing R]
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) : IsHomogeneous (omega R f) d := by
  change IsHomogeneous (omegaHom R f) d
  exact aeval_isWeightedHomogeneous_of_weighted hf _ (fun i => complete_isHomogeneous R (i + 1))

end LeanSF.SymmetricFunction
