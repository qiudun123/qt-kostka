module

public import SymmetricFunctions.DyckDeformedSeed
public import SymmetricFunctions.TouchSymmetricFunction
public import SymmetricFunctions.FiniteVirtualAlphabet

/-! A direct finite q-difference calculation for the genuine single-deformation descent. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem elementary_powerEvaluationSum (R A : Type*) [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] [Algebra ℚ A]
    (φ ψ : SymmetricFunction R →ₐ[R] A) (n : ℕ) :
    powerEvaluationSum R A φ ψ (elementary R n) =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, φ (elementary R a.1) * ψ (elementary R a.2) := by
  have he : (powerEvaluationSum R A φ ψ).comp (omega R).toAlgHom =
      powerEvaluationSum R A (φ.comp (omega R).toAlgHom) (ψ.comp (omega R).toAlgHom) := by
    apply power_algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_powerSum,
      map_smul, powerEvaluationSum_powerSum, smul_add]
  calc
    powerEvaluationSum R A φ ψ (elementary R n) =
        ((powerEvaluationSum R A φ ψ).comp (omega R).toAlgHom) (complete R n) := by
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_complete]
    _ = ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n,
        (φ.comp (omega R).toAlgHom) (complete R a.1) *
          (ψ.comp (omega R).toAlgHom) (complete R a.2) := by
      rw [he, complete_powerEvaluationSum]
    _ = _ := by simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, omega_complete]

theorem elementarySeries_powerEvaluationSum (R A : Type*) [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] [Algebra ℚ A]
    (φ ψ : SymmetricFunction R →ₐ[R] A) :
    PowerSeries.map (powerEvaluationSum R A φ ψ).toRingHom (elementarySeries R) =
      PowerSeries.map φ.toRingHom (elementarySeries R) *
        PowerSeries.map ψ.toRingHom (elementarySeries R) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_mul, elementarySeries, PowerSeries.coeff_mk]
  exact elementary_powerEvaluationSum R A φ ψ n

theorem letterEvaluation_elementary (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (a : A) (n : ℕ) :
    letterEvaluation R A a (elementary R n) = if n = 0 then 1 else if n = 1 then a else 0 := by
  change oneAlphabet A (degreeScale A a (mapCoefficients (algebraMap R A) (elementary R n))) = _
  rw [mapCoefficients_elementary, degreeScale_elementary, map_smul]
  rcases n with _ | n
  · simp only [pow_zero, elementary_zero, map_one, smul_eq_mul, one_mul, ite_true]
  · rcases n with _ | n
    · simp only [Nat.zero_add, pow_one, oneAlphabet_elementary_one, smul_eq_mul, mul_one,
        Nat.one_ne_zero, ite_false, ite_true]
    · rw [oneAlphabet_elementary_eq_zero A (n + 1 + 1) (by omega)]
      simp only [smul_eq_mul, mul_zero, Nat.add_one_ne_zero, ite_false]
      rw [ite_eq_right (by omega)]

theorem map_letterEvaluation_elementarySeries (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (a : A) :
    PowerSeries.map (letterEvaluation R A a).toRingHom (elementarySeries R) =
      1 + PowerSeries.C a * PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, elementarySeries, PowerSeries.coeff_mk]
  change letterEvaluation R A a (elementary R n) = _
  rw [letterEvaluation_elementary]
  rcases n with _ | n
  · simp
  · rcases n with _ | n <;> simp

theorem map_letterNegativeDegreeScale_elementarySeries (R A : Type*)
    [CommRing R] [CommRing A] [Algebra R A] (a : A) (b : R) :
    PowerSeries.map ((letterEvaluation R A a).comp
      ((negativeAlphabet R).comp (degreeScale R b))).toRingHom (elementarySeries R) =
        (FiniteKernel.geometricUnit (-(algebraMap R A b) * a) : PowerSeries A) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, elementarySeries, PowerSeries.coeff_mk,
    FiniteKernel.coeff_geometricUnit]
  change letterEvaluation R A a (negativeAlphabet R (degreeScale R b (elementary R n))) = _
  rw [degreeScale_elementary, map_smul, negativeAlphabet_elementary, map_smul,
    map_smul, letterEvaluation_complete]
  simp only [Algebra.smul_def, map_pow, map_neg, map_one, mul_pow]
  ring

theorem map_letterDifference_elementarySeries (R A : Type*)
    [CommRing R] [Algebra ℚ R] [CommRing A] [Algebra R A] [Algebra ℚ A]
    (a : A) (b : R) :
    PowerSeries.map ((letterEvaluation R A a).comp (differenceAlphabet R b)).toRingHom
        (elementarySeries R) =
      (1 + PowerSeries.C a * PowerSeries.X) *
        (FiniteKernel.geometricUnit (-(algebraMap R A b) * a) : PowerSeries A) := by
  have he : (letterEvaluation R A a).comp (differenceAlphabet R b) =
      powerEvaluationSum R A (letterEvaluation R A a)
        ((letterEvaluation R A a).comp ((negativeAlphabet R).comp (degreeScale R b))) := by
    apply power_algHom_ext
    intro k
    simp only [AlgHom.comp_apply, differenceAlphabet_powerSum, powerEvaluationSum_powerSum,
      degreeScale_powerSum, map_smul, negativeAlphabet_powerSum, letterEvaluation_powerSum,
      neg_smul, map_add, map_neg, smul_neg, one_smul, sub_eq_add_neg, add_smul]
  rw [he, elementarySeries_powerEvaluationSum, map_letterEvaluation_elementarySeries,
    map_letterNegativeDegreeScale_elementarySeries]

end LeanSF.SymmetricFunction

namespace LeanSF.CoefficientField.DyckPolynomial

open SymmetricFunction

noncomputable def geometricElementaryHom (r : ℕ) : Symmetric →ₐ[RationalFunction] Symmetric :=
  (differenceAlphabet RationalFunction (q ^ r)).comp (inverseOneMinusParameter 0).toAlgHom

noncomputable def geometricElementary (r n : ℕ) : Symmetric :=
  geometricElementaryHom r (elementary RationalFunction n)

theorem geometricElementary_touch (r n : ℕ) :
    geometricElementary r n =
      (touchGeneratingPolynomial n).eval (MvPolynomial.C (q ^ r)) := by
  exact (touchGeneratingHom_eval (q ^ r) (elementary RationalFunction n)).symm

@[simp] theorem geometricElementaryHom_powerSum (r : ℕ) (k : ℕ+) :
    geometricElementaryHom r (powerSum RationalFunction k) =
      ((1 - q ^ (r * (k : ℕ))) * (1 - q ^ (k : ℕ))⁻¹) • powerSum RationalFunction k := by
  simp only [geometricElementaryHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    inverseOneMinusParameter_powerSum, map_smul, differenceAlphabet_powerSum, smul_smul,
    show parameter 0 = q from rfl]
  rw [← pow_mul, mul_comm]

@[simp] theorem geometricElementary_zero_degree (r : ℕ) : geometricElementary r 0 = 1 := by
  rw [geometricElementary, elementary_zero, map_one]

theorem geometricElementary_succ_hom (r : ℕ) :
    geometricElementaryHom (r + 1) = powerEvaluationSum RationalFunction Symmetric
      (geometricElementaryHom r) (degreeScale RationalFunction (q ^ r)) := by
  apply power_algHom_ext
  intro k
  rw [geometricElementaryHom_powerSum, powerEvaluationSum_powerSum, geometricElementaryHom_powerSum,
    degreeScale_powerSum]
  have hn : 1 - q ^ (k : ℕ) ≠ 0 := one_sub_parameter_pow_ne_zero 0 k k.property
  rw [← add_smul]
  congr 1
  have hq : q ^ ((r + 1) * (k : ℕ)) = q ^ (r * (k : ℕ)) * q ^ (k : ℕ) := by
    rw [Nat.add_mul, Nat.one_mul, pow_add]
  rw [hq]
  field_simp [hn]
  ring

theorem geometricElementary_succ (r n : ℕ) :
    geometricElementary (r + 1) n =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal n,
        (q ^ r) ^ a.2 • (geometricElementary r a.1 * elementary RationalFunction a.2) := by
  rw [geometricElementary, geometricElementary_succ_hom, elementary_powerEvaluationSum]
  apply Finset.sum_congr rfl
  intro a _
  rw [degreeScale_elementary, mul_smul_comm]
  rfl

theorem addOneMinusParameter_geometric_hom (r : ℕ) :
    (addOneMinusParameterAlphabet 0).comp (geometricElementaryHom r) =
      powerEvaluationSum RationalFunction (Polynomial Symmetric)
        (Polynomial.CAlgHom.comp (geometricElementaryHom r))
        ((letterEvaluation RationalFunction (Polynomial Symmetric) Polynomial.X).comp
          (differenceAlphabet RationalFunction (q ^ r))) := by
  apply power_algHom_ext
  intro k
  simp only [AlgHom.comp_apply, geometricElementaryHom_powerSum,
    map_smul, addOneMinusParameterAlphabet_powerSum, powerEvaluationSum_powerSum,
    differenceAlphabet_powerSum, letterEvaluation_powerSum, Polynomial.CAlgHom_apply]
  rw [smul_add, smul_smul]
  congr 1
  rw [← pow_mul]
  congr 1
  exact inv_mul_cancel_right₀ (one_sub_parameter_pow_ne_zero 0 k k.property) _

theorem addOneMinusParameter_geometricSeries (r : ℕ) :
    PowerSeries.map (addOneMinusParameterAlphabet 0).toRingHom
        (PowerSeries.map (geometricElementaryHom r).toRingHom (elementarySeries RationalFunction)) =
      (PowerSeries.map Polynomial.C
          (PowerSeries.map (geometricElementaryHom r).toRingHom (elementarySeries RationalFunction)) *
        (1 + PowerSeries.C Polynomial.X * PowerSeries.X)) *
          (FiniteKernel.geometricUnit
            (-algebraMap RationalFunction (Polynomial Symmetric) (q ^ r) * Polynomial.X) :
            PowerSeries (Polynomial Symmetric)) := by
  change PowerSeries.map ((addOneMinusParameterAlphabet 0).comp
    (geometricElementaryHom r)).toRingHom (elementarySeries RationalFunction) = _
  rw [addOneMinusParameter_geometric_hom, elementarySeries_powerEvaluationSum,
    map_letterDifference_elementarySeries RationalFunction (Polynomial Symmetric)
      Polynomial.X (q ^ r), mul_assoc]
  rfl

theorem addOneMinusParameter_geometricSeries_cancel (r : ℕ) :
    (FiniteKernel.geometricUnit (-(Polynomial.X : Polynomial Symmetric)) :
      PowerSeries (Polynomial Symmetric)) *
        PowerSeries.map (addOneMinusParameterAlphabet 0).toRingHom
          (PowerSeries.map (geometricElementaryHom r).toRingHom (elementarySeries RationalFunction)) =
      PowerSeries.map Polynomial.C
          (PowerSeries.map (geometricElementaryHom r).toRingHom (elementarySeries RationalFunction)) *
        (FiniteKernel.geometricUnit
          (-algebraMap RationalFunction (Polynomial Symmetric) (q ^ r) * Polynomial.X) :
          PowerSeries (Polynomial Symmetric)) := by
  with_unfolding_all
   rw [addOneMinusParameter_geometricSeries]
   have hneg : PowerSeries.C (-(Polynomial.X : Polynomial Symmetric)) =
      -PowerSeries.C (Polynomial.X : Polynomial Symmetric) := by
     exact map_neg (PowerSeries.C : Polynomial Symmetric →+* PowerSeries (Polynomial Symmetric)) _
   have h : (1 + PowerSeries.C (Polynomial.X : Polynomial Symmetric) * PowerSeries.X) *
      (FiniteKernel.geometricUnit (-(Polynomial.X : Polynomial Symmetric)) :
        PowerSeries (Polynomial Symmetric)) = 1 := by
    have hh := FiniteKernel.geometric_factor_mul (-Polynomial.X : Polynomial Symmetric)
    rw [hneg] at hh
    convert hh using 1; ring
   calc
    _ = (PowerSeries.map Polynomial.C
          (PowerSeries.map (geometricElementaryHom r).toRingHom (elementarySeries RationalFunction)) *
        ((1 + PowerSeries.C Polynomial.X * PowerSeries.X) *
          (FiniteKernel.geometricUnit (-(Polynomial.X : Polynomial Symmetric)) :
            PowerSeries (Polynomial Symmetric)))) *
        (FiniteKernel.geometricUnit
          (-algebraMap RationalFunction (Polynomial Symmetric) (q ^ r) * Polynomial.X) :
          PowerSeries (Polynomial Symmetric)) := by ac_rfl
    _ = _ := by rw [h, mul_one]

theorem geometric_translation_finite (r n : ℕ) :
    (∑ h ∈ Finset.range (n + 1),
      (-(Polynomial.X : Polynomial Symmetric)) ^ h *
        addOneMinusParameterAlphabet 0 (geometricElementary r (n - h))) =
      ∑ h ∈ Finset.range (n + 1),
        (-algebraMap RationalFunction (Polynomial Symmetric) (q ^ r) * Polynomial.X) ^ h *
          Polynomial.C (geometricElementary r (n - h)) := by
  have hs := addOneMinusParameter_geometricSeries_cancel r
  conv_rhs at hs => rw [mul_comm]
  have h := congrArg (PowerSeries.coeff n) hs
  have hc (a : Polynomial Symmetric) (k : ℕ) :
      PowerSeries.coeff k (FiniteKernel.geometricUnit a : PowerSeries (Polynomial Symmetric)) =
        a ^ k := FiniteKernel.coeff_geometricUnit a k
  simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_map,
    Finset.sum_map, PowerSeries.coeff_map, hc,
    elementarySeries, PowerSeries.coeff_mk,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h
  with_unfolding_all exact h

theorem scalar_geometric_contraction (c : ℕ → Symmetric) (a : RationalFunction)
    (h : ℕ) (P : Polynomial Symmetric) :
    polynomialCoefficientContract RationalFunction Symmetric c
        ((algebraMap RationalFunction (Polynomial Symmetric) a * Polynomial.X) ^ h * P) =
      a ^ h • polynomialCoefficientContract RationalFunction Symmetric (fun k => c (k + h)) P := by
  have hp : (algebraMap RationalFunction (Polynomial Symmetric) a * Polynomial.X) ^ h * P =
      a ^ h • (P * Polynomial.X ^ h) := by
    rw [Algebra.smul_def, map_pow, mul_pow]
    ac_rfl
  rw [hp, map_smul, polynomialCoefficientContract_mul_X_pow]

theorem signedElementaryInt_one_shift (h k : ℕ) :
    signedElementaryInt RationalFunction (1 + ((k + h : ℕ) : ℤ)) =
      signedElementaryInt RationalFunction (((h + 1 : ℕ) : ℤ) + k) := by
  congr 1
  omega

theorem geometric_modes_convolution (r n : ℕ) :
    (∑ h ∈ Finset.range (n + 1), (-1 : RationalFunction) ^ (h + 1) •
      parameterD 0 ((h + 1 : ℕ) : ℤ) (geometricElementary r (n - h))) =
      ∑ h ∈ Finset.range (n + 1), (q ^ r) ^ h •
        (elementary RationalFunction (h + 1) * geometricElementary r (n - h)) := by
  let L := polynomialCoefficientContract RationalFunction Symmetric
    (fun k => signedElementaryInt RationalFunction (1 + (k : ℤ)))
  have hs := congrArg (fun P => -(L P)) (geometric_translation_finite r n)
  simp only [map_sum, ← Finset.sum_neg_distrib] at hs
  have hleft (h : ℕ) (f : Symmetric) :
      -(L ((-(Polynomial.X : Polynomial Symmetric)) ^ h * addOneMinusParameterAlphabet 0 f)) =
        (-1 : RationalFunction) ^ (h + 1) • parameterD 0 ((h + 1 : ℕ) : ℤ) f := by
    have hx : -(Polynomial.X : Polynomial Symmetric) =
        algebraMap RationalFunction (Polynomial Symmetric) (-1) * Polynomial.X := by
      simp only [map_neg, map_one]
      ring
    rw [hx]
    dsimp only [L]
    rw [scalar_geometric_contraction]
    simp only [signedElementaryInt_one_shift]
    change -((-1 : RationalFunction) ^ h • parameterD 0 ((h + 1 : ℕ) : ℤ) f) = _
    rw [← neg_smul, pow_succ, mul_neg_one]
  have hright (h : ℕ) (f : Symmetric) :
      -(L ((-algebraMap RationalFunction (Polynomial Symmetric) (q ^ r) * Polynomial.X) ^ h *
        Polynomial.C f)) = (q ^ r) ^ h • (elementary RationalFunction (h + 1) * f) := by
    rw [← map_neg (algebraMap RationalFunction (Polynomial Symmetric))]
    dsimp only [L]
    rw [scalar_geometric_contraction, polynomialCoefficientContract_C]
    have hi : (1 : ℤ) + ((0 + h : ℕ) : ℤ) = ((h + 1 : ℕ) : ℤ) := by omega
    rw [hi, signedElementaryInt_natCast, smul_mul_assoc, smul_smul, ← neg_smul]
    congr 1
    rw [neg_pow, pow_succ]
    have hh : (-1 : RationalFunction) ^ h * (-1 : RationalFunction) ^ h = 1 := by
      rw [← mul_pow]
      simp
    calc
      -((-1 : RationalFunction) ^ h * (q ^ r) ^ h * ((-1) ^ h * -1)) =
          ((-1 : RationalFunction) ^ h * (-1 : RationalFunction) ^ h) * (q ^ r) ^ h := by ring
      _ = _ := by rw [hh, one_mul]
  simp only [hleft, hright] at hs
  exact hs

theorem geometricElementary_succ_range (r n : ℕ) :
    geometricElementary (r + 1) n = ∑ h ∈ Finset.range (n + 1),
      (q ^ r) ^ h • (geometricElementary r (n - h) * elementary RationalFunction h) := by
  have h := geometricElementary_succ r n
  simp only [Finset.Nat.antidiagonal_eq_map', Finset.sum_map] at h
  with_unfolding_all exact h

theorem geometric_modes_difference (r n : ℕ) :
    (∑ h ∈ Finset.range (n + 1), (-1 : RationalFunction) ^ (h + 1) •
      parameterD 0 ((h + 1 : ℕ) : ℤ) (geometricElementary r (n - h))) =
      (q ^ r)⁻¹ • (geometricElementary (r + 1) (n + 1) - geometricElementary r (n + 1)) := by
  rw [geometric_modes_convolution, geometricElementary_succ_range]
  nth_rw 2 [Finset.sum_range_succ']
  simp only [pow_zero, elementary_zero, mul_one, one_smul, Nat.sub_zero]
  rw [add_sub_cancel_right]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  have hn : q ^ r ≠ 0 := pow_ne_zero _ (parameter_ne_zero 0)
  have hd : n + 1 - (h + 1) = n - h := by omega
  rw [hd, smul_smul, pow_succ, mul_comm _ (q ^ r), ← mul_assoc,
    inv_mul_cancel₀ hn, one_mul, mul_comm (geometricElementary r (n - h))]

end LeanSF.CoefficientField.DyckPolynomial
