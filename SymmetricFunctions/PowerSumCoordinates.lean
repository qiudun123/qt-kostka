module

public import SymmetricFunctions.PowerSum
public import Mathlib.Algebra.Algebra.Rat

/-! Power-sum coordinates over arbitrary commutative Q-algebras. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem powerSumTerms_fst_lt (k : ℕ) (a : powerSumTerms k) : a.val.1 < k :=
  (Finset.mem_filter.mp a.property).2.2

noncomputable def inverseNewtonCoefficient (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    SymmetricFunction R :=
  MvPolynomial.C (algebraMap ℚ R (((-1 : ℚ) ^ (k + 1) * k)⁻¹))

theorem inverseNewtonCoefficient_mul (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : 0 < k) :
    inverseNewtonCoefficient R k * ((-1) ^ (k + 1) * k) = 1 := by
  have hn : ((-1 : ℚ) ^ (k + 1) * k) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr hk.ne')
  have h := congrArg (fun r : ℚ => MvPolynomial.C (σ := ℕ) (algebraMap ℚ R r))
    (inv_mul_cancel₀ hn)
  simpa only [inverseNewtonCoefficient, map_mul, map_pow, map_neg, map_one, map_natCast] using h

@[simp] theorem map_inverseNewtonCoefficient {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : SymmetricFunction R →ₐ[R] SymmetricFunction R) (k : ℕ) :
    f (inverseNewtonCoefficient R k) = inverseNewtonCoefficient R k := by
  change f (algebraMap R (SymmetricFunction R) _) = algebraMap R (SymmetricFunction R) _
  exact f.commutes _

noncomputable def elementaryInPowerCoordinates (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : ℕ) : SymmetricFunction R :=
  if k = 0 then 1 else
    inverseNewtonCoefficient R k * (MvPolynomial.X (k - 1) +
      ∑ a : powerSumTerms k, (-1) ^ a.val.1 * elementaryInPowerCoordinates R a.val.1 *
        MvPolynomial.X (a.val.2 - 1))
termination_by k
decreasing_by exact powerSumTerms_fst_lt _ a

@[simp] theorem elementaryInPowerCoordinates_zero (R : Type*) [CommRing R] [Algebra ℚ R] :
    elementaryInPowerCoordinates R 0 = 1 := by
  rw [elementaryInPowerCoordinates, ite_eq_left rfl]

theorem elementaryInPowerCoordinates_pos (R : Type*) [CommRing R] [Algebra ℚ R]
    {k : ℕ} (hk : 0 < k) : elementaryInPowerCoordinates R k =
    inverseNewtonCoefficient R k * (MvPolynomial.X (k - 1) +
      ∑ a : powerSumTerms k, (-1) ^ a.val.1 * elementaryInPowerCoordinates R a.val.1 *
        MvPolynomial.X (a.val.2 - 1)) := by
  rw [elementaryInPowerCoordinates, ite_eq_right hk.ne']

/-- Sends the i-th polynomial generator to the actual stable p_(i+1). -/
noncomputable def powerSubstitution (R : Type*) [CommRing R] :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  MvPolynomial.aeval (fun i => powerSumAux R (i + 1))

/-- Expresses elementary generators in the independent power-coordinate variables. -/
noncomputable def inversePowerSubstitution (R : Type*) [CommRing R] [Algebra ℚ R] :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  MvPolynomial.aeval (fun i => elementaryInPowerCoordinates R (i + 1))

@[simp] theorem powerSubstitution_X (R : Type*) [CommRing R] (i : ℕ) :
    powerSubstitution R (MvPolynomial.X i) = powerSumAux R (i + 1) :=
  MvPolynomial.aeval_X _ _

@[simp] theorem inversePowerSubstitution_elementary (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : ℕ) : inversePowerSubstitution R (elementary R k) = elementaryInPowerCoordinates R k := by
  cases k with
  | zero => simp only [elementary_zero, map_one, elementaryInPowerCoordinates_zero]
  | succ k => simp only [elementary_succ, inversePowerSubstitution, MvPolynomial.aeval_X]

theorem powerSubstitution_elementaryInPowerCoordinates (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : ℕ) : powerSubstitution R (elementaryInPowerCoordinates R k) = elementary R k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      simp only [elementaryInPowerCoordinates_zero, map_one, elementary_zero]
    · have hpos := Nat.pos_of_ne_zero hk
      rw [elementaryInPowerCoordinates_pos R hpos]
      simp only [map_mul, map_add, map_sum, map_pow, map_neg, map_one,
        map_inverseNewtonCoefficient, powerSubstitution_X]
      rw [Nat.sub_add_cancel hpos, powerSumAux_pos R hpos]
      have hs : (∑ a : powerSumTerms k, (-1) ^ a.val.1 *
          powerSubstitution R (elementaryInPowerCoordinates R a.val.1) *
            powerSumAux R (a.val.2 - 1 + 1)) =
          ∑ a : powerSumTerms k, (-1) ^ a.val.1 * elementary R a.val.1 * powerSumAux R a.val.2 := by
        apply Finset.sum_congr rfl
        intro a _
        rw [ih a.val.1 (powerSumTerms_fst_lt k a), Nat.sub_add_cancel (powerSumTerms_snd_pos k a)]
      rw [hs, sub_add_cancel, ← mul_assoc, inverseNewtonCoefficient_mul R k hpos, one_mul]

theorem inversePowerSubstitution_powerSumAux (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : ℕ) (hk : 0 < k) : inversePowerSubstitution R (powerSumAux R k) =
      MvPolynomial.X (k - 1) := by
  revert hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rw [powerSumAux_pos R hk]
    simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
      inversePowerSubstitution_elementary]
    have hs : (∑ a : powerSumTerms k, (-1) ^ a.val.1 * elementaryInPowerCoordinates R a.val.1 *
        inversePowerSubstitution R (powerSumAux R a.val.2)) =
        ∑ a : powerSumTerms k, (-1) ^ a.val.1 * elementaryInPowerCoordinates R a.val.1 *
          MvPolynomial.X (a.val.2 - 1) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [ih a.val.2 (powerSumTerms_snd_lt k a) (powerSumTerms_snd_pos k a)]
    rw [hs, elementaryInPowerCoordinates_pos R hk, ← mul_assoc,
      mul_comm ((-1 : SymmetricFunction R) ^ (k + 1) * k),
      inverseNewtonCoefficient_mul R k hk, one_mul, add_sub_cancel_right]

theorem powerSubstitution_comp_inverse (R : Type*) [CommRing R] [Algebra ℚ R] :
    (powerSubstitution R).comp (inversePowerSubstitution R) = AlgHom.id R (SymmetricFunction R) := by
  ext i : 1
  simp only [AlgHom.comp_apply, inversePowerSubstitution, MvPolynomial.aeval_X,
    powerSubstitution_elementaryInPowerCoordinates, elementary_succ, AlgHom.id_apply]

theorem inversePowerSubstitution_comp_power (R : Type*) [CommRing R] [Algebra ℚ R] :
    (inversePowerSubstitution R).comp (powerSubstitution R) = AlgHom.id R (SymmetricFunction R) := by
  ext i : 1
  simp only [AlgHom.comp_apply, powerSubstitution_X,
    inversePowerSubstitution_powerSumAux R (i + 1) (Nat.succ_pos i),
    Nat.add_sub_cancel_right, AlgHom.id_apply]

/-- The forward map evaluates independent coordinate variables at actual power sums.
The inverse expresses an actual symmetric function in those coordinates. -/
noncomputable def powerSumAlgEquiv (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPolynomial ℕ R ≃ₐ[R] SymmetricFunction R :=
  AlgEquiv.ofAlgHom (powerSubstitution R) (inversePowerSubstitution R)
    (powerSubstitution_comp_inverse R) (inversePowerSubstitution_comp_power R)

@[simp] theorem powerSumAlgEquiv_X (R : Type*) [CommRing R] [Algebra ℚ R] (i : ℕ) :
    powerSumAlgEquiv R (MvPolynomial.X i) = powerSumAux R (i + 1) :=
  powerSubstitution_X R i

@[simp] theorem powerSumAlgEquiv_symm_powerSum (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ+) :
    (powerSumAlgEquiv R).symm (powerSum R k) = MvPolynomial.X ((k : ℕ) - 1) :=
  inversePowerSubstitution_powerSumAux R k k.property

theorem power_algHom_ext {R S : Type*} [CommRing R] [Algebra ℚ R]
    [CommSemiring S] [Algebra R S] {f g : SymmetricFunction R →ₐ[R] S}
    (h : ∀ k : ℕ+, f (powerSum R k) = g (powerSum R k)) : f = g := by
  have hc : f.comp (powerSumAlgEquiv R).toAlgHom = g.comp (powerSumAlgEquiv R).toAlgHom := by
    ext i : 1
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, powerSumAlgEquiv_X]
    exact h ⟨i + 1, Nat.succ_pos i⟩
  apply AlgHom.ext
  intro x
  have hx := DFunLike.congr_fun hc ((powerSumAlgEquiv R).symm x)
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using hx

noncomputable def powerEvaluation (R : Type*) [CommRing R] [Algebra ℚ R]
    (p : ℕ+ → SymmetricFunction R) : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  (MvPolynomial.aeval (fun i => p ⟨i + 1, Nat.succ_pos i⟩)).comp (powerSumAlgEquiv R).symm.toAlgHom

@[simp] theorem powerEvaluation_powerSum (R : Type*) [CommRing R] [Algebra ℚ R]
    (p : ℕ+ → SymmetricFunction R) (k : ℕ+) : powerEvaluation R p (powerSum R k) = p k := by
  simp only [powerEvaluation, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    powerSumAlgEquiv_symm_powerSum, MvPolynomial.aeval_X]
  congr 1
  apply Subtype.ext
  exact Nat.sub_add_cancel k.property

/-- A positive-indexed coordinate ring, kept distinct from elementary-indexed variables. -/
noncomputable def positivePowerSumAlgEquiv (R : Type*) [CommRing R] [Algebra ℚ R] :
    MvPolynomial ℕ+ R ≃ₐ[R] SymmetricFunction R :=
  (MvPolynomial.renameEquiv R Equiv.pnatEquivNat).trans (powerSumAlgEquiv R)

@[simp] theorem positivePowerSumAlgEquiv_X (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ+) :
    positivePowerSumAlgEquiv R (MvPolynomial.X k) = powerSum R k := by
  simp only [positivePowerSumAlgEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, powerSumAlgEquiv_X]
  change powerSumAux R ((k : ℕ) - 1 + 1) = powerSumAux R k
  exact congrArg (powerSumAux R) (Nat.sub_add_cancel k.property)

@[simp] theorem positivePowerSumAlgEquiv_symm_powerSum (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : ℕ+) : (positivePowerSumAlgEquiv R).symm (powerSum R k) = MvPolynomial.X k := by
  apply (positivePowerSumAlgEquiv R).injective
  simp only [AlgEquiv.apply_symm_apply, positivePowerSumAlgEquiv_X]

end LeanSF.SymmetricFunction
