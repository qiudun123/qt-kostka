module

public import SymmetricFunctions.ThetaOperator
public import SymmetricFunctions.SymmetricSeries
import all Mathlib.RingTheory.OreLocalization.Basic

/-!
# Elementary and complete Theta modes

`thetaElementary k` and `thetaComplete k` denote `Theta_(e_k)` and
`Theta_(h_k)`.  Both zero modes are the identity; positive modes kill constant
inputs.  Their generating series satisfy the two-sided inverse identity
`(∑_k Theta_(e_k) u^k) (∑_k (-1)^k Theta_(h_k) u^k) = 1`.

The series take values in the genuine endomorphism ring, whose multiplication
is composition.  The proof transports the classical elementary/complete
inverse identity through the algebra homomorphism `theta`; the coefficient
theorem is a finite convolution usable without manipulating series.
-/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/-- The elementary Theta mode `Theta_(e_k)` as a linear endomorphism of stable symmetric functions. -/
@[expose] noncomputable def thetaElementary (k : ℕ) : Module.End RationalFunction Symmetric :=
  theta (elementary RationalFunction k)

/-- The complete Theta mode `Theta_(h_k)` as a linear endomorphism of stable symmetric functions. -/
@[expose] noncomputable def thetaComplete (k : ℕ) : Module.End RationalFunction Symmetric :=
  theta (complete RationalFunction k)

/-- The elementary zero mode `Theta_(e_0) = Theta_1` is the identity endomorphism. -/
@[simp] theorem thetaElementary_zero : thetaElementary 0 = 1 := by
  rw [thetaElementary, elementary_zero, map_one]

/-- The complete zero mode `Theta_(h_0) = Theta_1` is the identity endomorphism. -/
@[simp] theorem thetaComplete_zero : thetaComplete 0 = 1 := by
  rw [thetaComplete, complete_zero, map_one]

/-- The elementary Theta mode of index `k` raises homogeneous degree by `k`, allowing zero output on
constants. -/
theorem thetaElementary_isHomogeneous (k : ℕ) {n : ℕ} {g : Symmetric} (hg : IsHomogeneous g n) :
    IsHomogeneous (thetaElementary k g) (k + n) :=
  theta_isHomogeneous (elementary_isHomogeneous RationalFunction k) hg

/-- The complete Theta mode of index `k` raises homogeneous degree by `k`, allowing zero output on
constants. -/
theorem thetaComplete_isHomogeneous (k : ℕ) {n : ℕ} {g : Symmetric} (hg : IsHomogeneous g n) :
    IsHomogeneous (thetaComplete k g) (k + n) :=
  theta_isHomogeneous (complete_isHomogeneous RationalFunction k) hg

/-- On input `1`, the elementary zero mode gives `1` and every positive elementary mode gives `0`. -/
theorem thetaElementary_one_input (k : ℕ) : thetaElementary k 1 = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    rw [thetaElementary_zero, Module.End.one_apply, ite_eq_left rfl]
  · rw [ite_eq_right hk]
    exact theta_pos_one_input (elementary_isHomogeneous RationalFunction k) (Nat.pos_of_ne_zero hk)

/-- On input `1`, the complete zero mode gives `1` and every positive complete mode gives `0`. -/
theorem thetaComplete_one_input (k : ℕ) : thetaComplete k 1 = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    rw [thetaComplete_zero, Module.End.one_apply, ite_eq_left rfl]
  · rw [ite_eq_right hk]
    exact theta_pos_one_input (complete_isHomogeneous RationalFunction k) (Nat.pos_of_ne_zero hk)

/-- The formal generating series `∑_k Theta_(e_k) u^k` in the endomorphism ring. -/
@[expose] noncomputable def thetaSeries : PowerSeries (Module.End RationalFunction Symmetric) :=
  PowerSeries.map theta.toRingHom (elementarySeries RationalFunction)

/-- The formal series `∑_k (-1)^k Theta_(h_k) u^k`, a two-sided inverse of `thetaSeries`. -/
@[expose] noncomputable def thetaInverseSeries : PowerSeries (Module.End RationalFunction Symmetric) :=
  PowerSeries.map theta.toRingHom (PowerSeries.rescale (-1) (completeSeries RationalFunction))

/-- The coefficient of degree `k` in the elementary Theta series is `Theta_(e_k)`. -/
@[simp] theorem coeff_thetaSeries (k : ℕ) : PowerSeries.coeff k thetaSeries = thetaElementary k := by
  simp only [thetaSeries, PowerSeries.coeff_map, elementarySeries, PowerSeries.coeff_mk]
  rfl

/-- The coefficient of degree `k` in the inverse Theta series is `(-1)^k Theta_(h_k)`. -/
@[simp] theorem coeff_thetaInverseSeries (k : ℕ) :
    PowerSeries.coeff k thetaInverseSeries = (-1 : RationalFunction) ^ k • thetaComplete k := by
  with_unfolding_all
    simp only [thetaInverseSeries, PowerSeries.coeff_map, PowerSeries.coeff_rescale,
      completeSeries, PowerSeries.coeff_mk]
    change theta ((-1 : Symmetric) ^ k * complete RationalFunction k) =
      (-1 : RationalFunction) ^ k • theta (complete RationalFunction k)
    have hs : ((-1 : Symmetric) ^ k * complete RationalFunction k) =
        ((-1 : RationalFunction) ^ k) • complete RationalFunction k := by
      simp only [Algebra.smul_def, map_pow, map_neg, map_one]
    rw [hs]
    exact theta.toLinearMap.map_smul _ _

/-- The alternating complete Theta series multiplied on the left of the elementary Theta series is
the identity series. -/
theorem thetaInverseSeries_mul_thetaSeries : thetaInverseSeries * thetaSeries = 1 := by
  have h := congrArg (PowerSeries.map theta.toRingHom) (completeSeries_elementarySeries RationalFunction)
  simpa only [thetaSeries, thetaInverseSeries, map_mul, map_one] using h

/-- The elementary Theta series multiplied on the left of the alternating complete Theta series is
the identity series. -/
theorem thetaSeries_mul_thetaInverseSeries : thetaSeries * thetaInverseSeries = 1 := by
  have hs : elementarySeries RationalFunction * PowerSeries.rescale (-1) (completeSeries RationalFunction) = 1 := by
    rw [mul_comm, completeSeries_elementarySeries]
  have h := congrArg (PowerSeries.map theta.toRingHom) hs
  simpa only [thetaSeries, thetaInverseSeries, map_mul, map_one] using h

/-- The finite coefficient identity `∑_(i+j=k) (-1)^i Theta_(h_i) Theta_(e_j) = δ_(k,0) Id`, with
operator multiplication meaning composition. -/
theorem thetaComplete_elementary_convolution (k : ℕ) :
    (∑ a ∈ Finset.HasAntidiagonal.antidiagonal k,
      (-1 : RationalFunction) ^ a.1 • (thetaComplete a.1 * thetaElementary a.2)) =
      if k = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff k) thetaInverseSeries_mul_thetaSeries
  simpa only [PowerSeries.coeff_mul, coeff_thetaInverseSeries, coeff_thetaSeries,
    smul_mul_assoc, PowerSeries.coeff_one] using h

end LeanSF.CoefficientField
