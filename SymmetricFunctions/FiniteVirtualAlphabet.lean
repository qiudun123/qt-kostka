module

public import SymmetricFunctions.PowerSeriesPartialFractions
public import SymmetricFunctions.PolynomialCoefficientContract
public import SymmetricFunctions.OneAlphabetBaseChange
public import SymmetricFunctions.DegreeScale
public import SymmetricFunctions.CompleteAddition
public import SymmetricFunctions.DifferenceAlphabetSeries
public import SymmetricFunctions.ZeroAlphabet
public import SymmetricFunctions.VertexLaurent
public import SymmetricFunctions.ParameterVertex
public import SymmetricFunctions.DyckPolynomialLowering
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## FinitePolynomialResidues -/

section

/-! Positive modes of the actual finite rational kernel and polynomial residue contraction. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {K ι : Type*} [Field K] [DecidableEq ι]

theorem geometricRatio_positive_coefficient (s : Finset ι) (u : ι → K) (b : K)
    (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0) (k : ℕ) (hk : 0 < k) :
    PowerSeries.coeff k (geometricRatio s u b) =
      ∑ i ∈ s, ((1 - b) * differenceWeight s u b i) * u i ^ k := by
  have h := geometricSeries_partial_fractions (RingHom.id K) s u b hu h0
  simp only [RingHom.id_apply] at h
  rw [h]
  simp only [map_add, map_sum, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
    coeff_geometricUnit, hk.ne', ite_false, zero_add]

theorem geometricRatio_positive_contraction (s : Finset ι) (u : ι → K) (b : K)
    (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0) (k : ℕ) (hk : 0 < k)
    (P : Polynomial K) :
    polynomialCoefficientContract K K
      (fun r => PowerSeries.coeff (k + r) (geometricRatio s u b)) P =
        ∑ i ∈ s, ((1 - b) * differenceWeight s u b i * u i ^ k) * P.eval (u i) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hP, hQ]
  | monomial r a =>
    rw [polynomialCoefficientContract_monomial,
      geometricRatio_positive_coefficient s u b hu h0 (k + r) (by omega), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_monomial, pow_add]
    ring

end LeanSF.FiniteKernel

end

/-! ## FiniteVirtualAlphabet -/

section

/-! Ordinary and virtual finite alphabets, evaluated in any coefficient algebra. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

noncomputable def letterEvaluation (a : A) : SymmetricFunction R →ₐ[R] A :=
  ((oneAlphabet A).restrictScalars R).comp
    (((degreeScale A a).restrictScalars R).comp (coefficientBaseChange R A))

@[simp] theorem letterEvaluation_powerSum (a : A) (k : ℕ+) :
    letterEvaluation R A a (powerSum R k) = a ^ (k : ℕ) := by
  change oneAlphabet A (degreeScale A a (coefficientBaseChange R A (powerSum R k))) = _
  rw [coefficientBaseChange_powerSum, degreeScale_powerSum, map_smul,
    oneAlphabet_powerSum, smul_eq_mul, mul_one]

@[simp] theorem letterEvaluation_complete (a : A) (n : ℕ) :
    letterEvaluation R A a (complete R n) = a ^ n := by
  change oneAlphabet A (degreeScale A a (mapCoefficients (algebraMap R A) (complete R n))) = _
  rw [mapCoefficients_complete, degreeScale_complete, map_smul, oneAlphabet_complete,
    smul_eq_mul, mul_one]

theorem map_letterEvaluation_completeSeries (a : A) :
    PowerSeries.map (letterEvaluation R A a).toRingHom (completeSeries R) =
      (FiniteKernel.geometricUnit a : PowerSeries A) := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, completeSeries, PowerSeries.coeff_mk,
    FiniteKernel.coeff_geometricUnit]
  change letterEvaluation R A a (complete R n) = _
  exact letterEvaluation_complete R A a n

variable [Algebra ℚ R]

noncomputable def finiteAlphabetEvaluation {ι : Type*} (s : Finset ι) (u : ι → A) :
    SymmetricFunction R →ₐ[R] A :=
  powerEvaluationInto R A (fun k => ∑ i ∈ s, u i ^ (k : ℕ))

@[simp] theorem finiteAlphabetEvaluation_powerSum {ι : Type*}
    (s : Finset ι) (u : ι → A) (k : ℕ+) :
    finiteAlphabetEvaluation R A s u (powerSum R k) = ∑ i ∈ s, u i ^ (k : ℕ) :=
  powerEvaluationInto_powerSum R A _ k

theorem finiteAlphabetEvaluation_insert {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u : ι → A) (i : ι) (hi : i ∉ s) :
    finiteAlphabetEvaluation R A (insert i s) u =
      powerEvaluationSum R A (letterEvaluation R A (u i)) (finiteAlphabetEvaluation R A s u) := by
  apply power_algHom_ext
  intro k
  rw [finiteAlphabetEvaluation_powerSum, powerEvaluationSum_powerSum,
    letterEvaluation_powerSum, finiteAlphabetEvaluation_powerSum, Finset.sum_insert hi]

theorem finiteAlphabetEvaluation_empty {ι : Type*} (u : ι → A) :
    finiteAlphabetEvaluation R A ∅ u = (Algebra.ofId R A).comp (zeroAlphabet R) := by
  apply power_algHom_ext
  intro k
  rw [finiteAlphabetEvaluation_powerSum, Finset.sum_empty, AlgHom.comp_apply,
    zeroAlphabet_of_isHomogeneous_pos R (powerSum_isHomogeneous R k) k.property, map_zero]

theorem finiteAlphabetEvaluation_specialize (N : ℕ) (u : Fin N → A)
    (f : SymmetricFunction R) :
    finiteAlphabetEvaluation R A Finset.univ u f =
      MvPolynomial.aeval u (specialize R N f).val := by
  let φ : SymmetricFunction R →ₐ[R] MvPolynomial (Fin N) R :=
    (MvPolynomial.symmetricSubalgebra (Fin N) R).val.comp (specialize R N)
  have he : finiteAlphabetEvaluation R A Finset.univ u = (MvPolynomial.aeval u).comp φ := by
    apply power_algHom_ext
    intro k
    rw [finiteAlphabetEvaluation_powerSum]
    change (∑ i : Fin N, u i ^ (k : ℕ)) =
      MvPolynomial.aeval u (specialize R N (powerSum R k)).val
    rw [specialize_powerSum]
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
  exact DFunLike.congr_fun he f

noncomputable def virtualAlphabetEvaluation {ι : Type*} (b : R) (s : Finset ι) (u : ι → A) :
    SymmetricFunction R →ₐ[R] A :=
  (finiteAlphabetEvaluation R A s u).comp ((differenceAlphabet R b).comp (negativeAlphabet R))

@[simp] theorem virtualAlphabetEvaluation_powerSum {ι : Type*}
    (b : R) (s : Finset ι) (u : ι → A) (k : ℕ+) :
    virtualAlphabetEvaluation R A b s u (powerSum R k) =
      (b ^ (k : ℕ) - 1) • ∑ i ∈ s, u i ^ (k : ℕ) := by
  change finiteAlphabetEvaluation R A s u
    (differenceAlphabet R b (negativeAlphabet R (powerSum R k))) = _
  rw [negativeAlphabet_powerSum, map_smul, differenceAlphabet_powerSum,
    map_smul, map_smul, finiteAlphabetEvaluation_powerSum, smul_smul]
  congr 1
  ring

theorem virtualAlphabetEvaluation_erase_powerSum {ι : Type*} [DecidableEq ι]
    (b : R) (s : Finset ι) (u : ι → A) (i : ι) (hi : i ∈ s) (k : ℕ+) :
    virtualAlphabetEvaluation R A b (s.erase i) u (powerSum R k) =
      virtualAlphabetEvaluation R A b s u (powerSum R k) + (1 - b ^ (k : ℕ)) • u i ^ (k : ℕ) := by
  rw [virtualAlphabetEvaluation_powerSum, virtualAlphabetEvaluation_powerSum,
    ← Finset.sum_erase_add s (fun j => u j ^ (k : ℕ)) hi]
  simp only [smul_add, sub_smul, one_smul]
  abel

variable [Algebra ℚ A]

theorem map_finiteAlphabetEvaluation_completeSeries {ι : Type*}
    (s : Finset ι) (u : ι → A) :
    PowerSeries.map (finiteAlphabetEvaluation R A s u).toRingHom (completeSeries R) =
      FiniteKernel.geometricProductInverse s u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [finiteAlphabetEvaluation_empty]
    simp only [FiniteKernel.geometricProductInverse, Finset.prod_empty]
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map]
    simp only [completeSeries, PowerSeries.coeff_mk]
    change algebraMap R A (zeroAlphabet R (complete R n)) = PowerSeries.coeff n 1
    cases n with
    | zero => simp only [complete_zero, map_one, PowerSeries.coeff_one, ite_true]
    | succ n =>
      rw [zeroAlphabet_of_isHomogeneous_pos R (complete_isHomogeneous R (n + 1))
        (Nat.succ_pos n), map_zero]
      simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false]
  | @insert i s hi ih =>
    rw [finiteAlphabetEvaluation_insert R A s u i hi,
      completeSeries_powerEvaluationSum, map_letterEvaluation_completeSeries, ih]
    simpa only [FiniteKernel.geometricProductInverse] using
      (Finset.prod_insert (f := fun j => (FiniteKernel.geometricUnit (u j) : PowerSeries A)) hi).symm

theorem map_finiteAlphabetEvaluation_vertexExteriorSeries {ι : Type*}
    (s : Finset ι) (u : ι → A) :
    PowerSeries.map (finiteAlphabetEvaluation R A s u).toRingHom (vertexExteriorSeries R) =
      FiniteKernel.geometricFactors s u := by
  have hmul : vertexExteriorSeries R * completeSeries R = 1 := by
    rw [vertexExteriorSeries_eq_rescale]
    exact elementarySeries_completeSeries R
  have h := congrArg (PowerSeries.map (finiteAlphabetEvaluation R A s u).toRingHom) hmul
  rw [map_mul, map_one, map_finiteAlphabetEvaluation_completeSeries] at h
  calc
    _ = PowerSeries.map (finiteAlphabetEvaluation R A s u).toRingHom (vertexExteriorSeries R) *
        (FiniteKernel.geometricFactors s u * FiniteKernel.geometricProductInverse s u) := by
      rw [FiniteKernel.geometricFactors_mul_inverse, mul_one]
    _ = (PowerSeries.map (finiteAlphabetEvaluation R A s u).toRingHom (vertexExteriorSeries R) *
        FiniteKernel.geometricProductInverse s u) * FiniteKernel.geometricFactors s u := by ring
    _ = _ := by rw [h, one_mul]

theorem map_finiteAlphabetEvaluation_negative_degree_completeSeries {ι : Type*}
    (s : Finset ι) (u : ι → A) (b : R) :
    PowerSeries.map ((finiteAlphabetEvaluation R A s u).comp
      ((negativeAlphabet R).comp (degreeScale R b))).toRingHom (completeSeries R) =
        FiniteKernel.geometricFactors s (fun i => algebraMap R A b * u i) := by
  rw [← FiniteKernel.rescale_geometricFactors (algebraMap R A b) s u,
    ← map_finiteAlphabetEvaluation_vertexExteriorSeries R A s u]
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, completeSeries,
    vertexExteriorSeries, PowerSeries.coeff_mk]
  change finiteAlphabetEvaluation R A s u
    (negativeAlphabet R (degreeScale R b (complete R n))) =
      (algebraMap R A b) ^ n * finiteAlphabetEvaluation R A s u
        ((-1 : R) ^ n • elementary R n)
  rw [degreeScale_complete, map_smul, negativeAlphabet_complete, map_smul]
  simp only [Algebra.smul_def, map_pow]

theorem map_finiteAlphabetEvaluation_difference_completeSeries {ι : Type*}
    (s : Finset ι) (u : ι → A) (b : R) :
    PowerSeries.map ((finiteAlphabetEvaluation R A s u).comp (differenceAlphabet R b)).toRingHom
      (completeSeries R) = FiniteKernel.geometricRatio s u (algebraMap R A b) := by
  have he : (finiteAlphabetEvaluation R A s u).comp (differenceAlphabet R b) =
      powerEvaluationSum R A (finiteAlphabetEvaluation R A s u)
        ((finiteAlphabetEvaluation R A s u).comp ((negativeAlphabet R).comp (degreeScale R b))) := by
    apply power_algHom_ext
    intro k
    simp only [AlgHom.comp_apply, differenceAlphabet_powerSum, powerEvaluationSum_powerSum,
      degreeScale_powerSum, map_smul, negativeAlphabet_powerSum, neg_smul, smul_neg,
      map_neg, map_add, sub_eq_add_neg, add_smul, one_smul]
  rw [he, completeSeries_powerEvaluationSum, map_finiteAlphabetEvaluation_completeSeries,
    map_finiteAlphabetEvaluation_negative_degree_completeSeries, FiniteKernel.geometricRatio,
    mul_comm]

theorem map_virtualAlphabetEvaluation_vertexExteriorSeries {ι : Type*}
    (b : R) (s : Finset ι) (u : ι → A) :
    PowerSeries.map (virtualAlphabetEvaluation R A b s u).toRingHom (vertexExteriorSeries R) =
      FiniteKernel.geometricRatio s u (algebraMap R A b) := by
  rw [← map_finiteAlphabetEvaluation_difference_completeSeries R A s u b]
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, vertexExteriorSeries, completeSeries, PowerSeries.coeff_mk]
  change finiteAlphabetEvaluation R A s u
      (differenceAlphabet R b (negativeAlphabet R ((-1 : R) ^ n • elementary R n))) =
    finiteAlphabetEvaluation R A s u (differenceAlphabet R b (complete R n))
  rw [map_smul, negativeAlphabet_elementary, smul_smul, ← mul_pow,
    neg_mul_neg, one_mul, one_pow, one_smul]

end LeanSF.SymmetricFunction

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel

variable {A ι : Type*} [Field A] [Algebra RationalFunction A]

theorem virtualAlphabetEvaluation_qMinusOne (s : Finset ι) (u : ι → A) :
    virtualAlphabetEvaluation RationalFunction A q s u =
      (finiteAlphabetEvaluation RationalFunction A s u).comp qMinusOne.toAlgHom := by
  apply power_algHom_ext
  intro k
  rw [virtualAlphabetEvaluation_powerSum, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    qMinusOne_powerSum, map_smul, finiteAlphabetEvaluation_powerSum]

theorem virtualAlphabetEvaluation_specialize (N : ℕ) (u : Fin N → A) (f : Symmetric) :
    virtualAlphabetEvaluation RationalFunction A q Finset.univ u f =
      MvPolynomial.aeval u (specialize RationalFunction N (qMinusOne f)).val := by
  rw [virtualAlphabetEvaluation_qMinusOne, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    finiteAlphabetEvaluation_specialize]

variable [Algebra ℚ A]

theorem virtual_parameterD_one_positive [DecidableEq ι]
    (s : Finset ι) (u : ι → A) (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0)
    (a : ℕ) (ha : 0 < a) :
    virtualAlphabetEvaluation RationalFunction A q s u (parameterD 0 a 1) =
      ∑ i ∈ s, ((1 - algebraMap RationalFunction A q) *
        differenceWeight s u (algebraMap RationalFunction A q) i) * u i ^ a := by
  rw [parameterD_one_nat]
  have h := congrArg (PowerSeries.coeff a)
    (map_virtualAlphabetEvaluation_vertexExteriorSeries RationalFunction A q s u)
  simp only [PowerSeries.coeff_map, vertexExteriorSeries, PowerSeries.coeff_mk] at h
  change virtualAlphabetEvaluation RationalFunction A q s u
    ((-1 : RationalFunction) ^ a • elementary RationalFunction a) =
      PowerSeries.coeff a (geometricRatio s u (algebraMap RationalFunction A q)) at h
  rw [h, geometricRatio_positive_coefficient s u (algebraMap RationalFunction A q) hu h0 a ha]

theorem virtual_parameterD_positive [DecidableEq ι]
    (s : Finset ι) (u : ι → A) (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0)
    (f : Symmetric) (a : ℕ) (ha : 0 < a) :
    virtualAlphabetEvaluation RationalFunction A q s u (parameterD 0 a f) =
      ∑ i ∈ s, ((1 - algebraMap RationalFunction A q) *
        differenceWeight s u (algebraMap RationalFunction A q) i * u i ^ a) *
          virtualAlphabetEvaluation RationalFunction A q (s.erase i) u f := by
  obtain ⟨p, rfl⟩ := (powerSumAlgEquiv RationalFunction).surjective f
  induction p using MvPolynomial.induction_on generalizing a with
  | C c =>
    rw [powerSumAlgEquiv_C]
    have hc : (MvPolynomial.C c : Symmetric) = c • 1 := by
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]
    rw [hc, map_smul, map_smul, virtual_parameterD_one_positive s u hu h0 a ha]
    simp only [Algebra.smul_def, mul_one, AlgHom.commutes, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  | add p r hp hr =>
    simp only [map_add, hp a ha, hr a ha, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, powerSumAlgEquiv_X]
    let k : ℕ+ := ⟨i + 1, Nat.succ_pos i⟩
    let g := powerSumAlgEquiv RationalFunction p
    change virtualAlphabetEvaluation RationalFunction A q s u
        (parameterD 0 a (g * powerSum RationalFunction k)) =
      ∑ h ∈ s, ((1 - algebraMap RationalFunction A q) *
        differenceWeight s u (algebraMap RationalFunction A q) h * u h ^ a) *
          virtualAlphabetEvaluation RationalFunction A q (s.erase h) u
            (g * powerSum RationalFunction k)
    rw [mul_comm g (powerSum RationalFunction k)]
    have hd := parameterD_commutator_powerSum 0 (a : ℤ) k g
    have hcast : (a : ℤ) + (k : ℕ) = ((a + (k : ℕ) : ℕ) : ℤ) := by omega
    rw [hcast] at hd
    change parameterD 0 a (powerSum RationalFunction k * g) -
        powerSum RationalFunction k * parameterD 0 a g =
      (1 - q ^ (k : ℕ)) • parameterD 0 ((a + (k : ℕ) : ℕ) : ℤ) g at hd
    rw [eq_add_of_sub_eq hd]
    simp only [map_add, map_smul, map_mul]
    rw [hp a ha, hp (a + (k : ℕ)) (by omega), Finset.smul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h hh
    rw [virtualAlphabetEvaluation_erase_powerSum RationalFunction A q s u h hh k, pow_add]
    simp only [Algebra.smul_def, map_sub, map_pow, map_one]
    ring

namespace DyckPolynomial

noncomputable def evaluate (j : ℕ) (s : Finset ι) (u : ι → A) (y : Fin j → A) :
    Level j →ₐ[RationalFunction] A := by
  refine { MvPolynomial.eval₂Hom
    (virtualAlphabetEvaluation RationalFunction A q s u).toRingHom y with commutes' := ?_ }
  intro r
  change MvPolynomial.eval₂ (virtualAlphabetEvaluation RationalFunction A q s u).toRingHom y
    (MvPolynomial.C (MvPolynomial.C r)) = _
  rw [MvPolynomial.eval₂_C]
  exact (virtualAlphabetEvaluation RationalFunction A q s u).commutes r

omit [Algebra ℚ A] in
theorem evaluate_monomial {j : ℕ} (s : Finset ι) (u : ι → A) (y : Fin j → A)
    (d : Fin j →₀ ℕ) (f : Symmetric) :
    evaluate j s u y (MvPolynomial.monomial d f) =
      virtualAlphabetEvaluation RationalFunction A q s u f * ∏ i : Fin j, y i ^ d i := by
  change MvPolynomial.eval₂ (virtualAlphabetEvaluation RationalFunction A q s u).toRingHom y
    (MvPolynomial.monomial d f) = _
  rw [MvPolynomial.eval₂_monomial]
  congr 1
  exact Finsupp.prod_fintype d (fun i e => y i ^ e) (fun i => pow_zero (y i))

theorem evaluate_lower_monomial [DecidableEq ι] {j : ℕ}
    (s : Finset ι) (u : ι → A) (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0)
    (y : Fin j → A) (d : Fin (j + 1) →₀ ℕ) (hd : 0 < d (Fin.last j)) (f : Symmetric) :
    evaluate j s u y (lower j (MvPolynomial.monomial d f)) =
      ∑ i ∈ s, ((1 - algebraMap RationalFunction A q) *
        differenceWeight s u (algebraMap RationalFunction A q) i) *
          evaluate (j + 1) (s.erase i) u (Fin.snoc y (u i)) (MvPolynomial.monomial d f) := by
  rw [lower_monomial, evaluate_monomial,
    virtual_parameterD_positive s u hu h0 f (d (Fin.last j)) hd, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [evaluate_monomial, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, initialExponent_apply]
  ring

theorem evaluate_lower_X_mul [DecidableEq ι] {j : ℕ}
    (s : Finset ι) (u : ι → A) (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0)
    (y : Fin j → A) (F : Level (j + 1)) :
    evaluate j s u y (lower j (MvPolynomial.X (Fin.last j) * F)) =
      ∑ i ∈ s, ((1 - algebraMap RationalFunction A q) *
        differenceWeight s u (algebraMap RationalFunction A q) i) *
          evaluate (j + 1) (s.erase i) u (Fin.snoc y (u i))
            (MvPolynomial.X (Fin.last j) * F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [mul_add, map_add, hP, hQ, Finset.sum_add_distrib]
  | monomial d f =>
    have hm : MvPolynomial.X (Fin.last j) * MvPolynomial.monomial d f =
        MvPolynomial.monomial (Finsupp.single (Fin.last j) 1 + d) f := by
      change MvPolynomial.monomial (Finsupp.single (Fin.last j) 1) 1 *
        MvPolynomial.monomial d f = _
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hm]
    apply evaluate_lower_monomial s u hu h0 y _ _ f
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    omega

theorem evaluate_lower_of_last_dvd [DecidableEq ι] {j : ℕ}
    (s : Finset ι) (u : ι → A) (hu : Set.InjOn u s) (h0 : ∀ i ∈ s, u i ≠ 0)
    (y : Fin j → A) (F : Level (j + 1)) (hF : MvPolynomial.X (Fin.last j) ∣ F) :
    evaluate j s u y (lower j F) =
      (1 - algebraMap RationalFunction A q) * ∑ i ∈ s,
        differenceWeight s u (algebraMap RationalFunction A q) i *
          evaluate (j + 1) (s.erase i) u (Fin.snoc y (u i)) F := by
  obtain ⟨G, rfl⟩ := hF
  rw [evaluate_lower_X_mul s u hu h0 y G, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end DyckPolynomial

end LeanSF.CoefficientField

end

