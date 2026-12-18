module

public import SymmetricFunctions.DyckThetaModes
public import SymmetricFunctions.DyckStarRaisingTwice
public import SymmetricFunctions.DyckSingleDeformation
public import SymmetricFunctions.MacdonaldSingleRowThetaRecurrence
public import SymmetricFunctions.PolynomialCoefficientProduct
public import SymmetricFunctions.VertexProduct
import all Mathlib.RingTheory.OreLocalization.Basic
import all Mathlib.Algebra.Polynomial.Basic
import all Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Tactic.LinearCombination

/-! Finite interaction kernels for the actual one-mark projected C moment. -/

@[expose] public section

namespace LeanSF.CoefficientField.DyckPolynomial

open SymmetricFunction FiniteKernel

noncomputable def lowerPairKernel : PowerSeries RationalFunction :=
  (1 - PowerSeries.X) * (geometricUnit q : PowerSeries RationalFunction)

noncomputable def macdonaldPairKernel : PowerSeries RationalFunction :=
  lowerPairKernel * (1 - PowerSeries.C (q * t) * PowerSeries.X) *
    (geometricUnit t : PowerSeries RationalFunction)

theorem lowerPairKernel_clear :
    (1 - PowerSeries.C q * PowerSeries.X) * lowerPairKernel =
      1 - PowerSeries.X := by
  rw [lowerPairKernel]
  calc
    _ = (1 - PowerSeries.X) *
        ((1 - PowerSeries.C q * PowerSeries.X) *
          (geometricUnit q : PowerSeries RationalFunction)) := by ring
    _ = _ := by rw [geometric_factor_mul, mul_one]

theorem macdonaldPairKernel_clear :
    (1 - PowerSeries.C t * PowerSeries.X) * macdonaldPairKernel =
      (1 - PowerSeries.C (q * t) * PowerSeries.X) * lowerPairKernel := by
  rw [macdonaldPairKernel]
  calc
    _ = ((1 - PowerSeries.C (q * t) * PowerSeries.X) * lowerPairKernel) *
        ((1 - PowerSeries.C t * PowerSeries.X) *
          (geometricUnit t : PowerSeries RationalFunction)) := by ring
    _ = _ := by rw [geometric_factor_mul, mul_one]

theorem pairKernel_balance :
    (1 - PowerSeries.C t * PowerSeries.X) * macdonaldPairKernel -
        PowerSeries.C (1 - t) * lowerPairKernel =
      PowerSeries.C t * (1 - PowerSeries.X) := by
  rw [macdonaldPairKernel_clear]
  calc
    _ = PowerSeries.C t *
        ((1 - PowerSeries.C q * PowerSeries.X) * lowerPairKernel) := by
      rw [map_sub, map_one, map_mul]
      ring
    _ = _ := by rw [lowerPairKernel_clear]

theorem coeff_linearFactor_zero {A : Type*} [CommRing A] (c : A) (K : PowerSeries A) :
    PowerSeries.coeff 0 ((1 - PowerSeries.C c * PowerSeries.X) * K) =
      PowerSeries.coeff 0 K := by
  rw [sub_mul, one_mul, mul_assoc, mul_comm PowerSeries.X K, ← mul_assoc]
  simp only [map_sub, PowerSeries.coeff_zero_mul_X, sub_zero]

theorem coeff_linearFactor_succ {A : Type*} [CommRing A]
    (c : A) (K : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((1 - PowerSeries.C c * PowerSeries.X) * K) =
      PowerSeries.coeff (n + 1) K - c * PowerSeries.coeff n K := by
  rw [sub_mul, one_mul, mul_assoc, mul_comm PowerSeries.X K, ← mul_assoc]
  simp only [map_sub, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]

theorem sum_coeff_linearFactor {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (c : R) (K : PowerSeries R) (W : ℕ → A) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 2),
        PowerSeries.coeff r ((1 - PowerSeries.C c * PowerSeries.X) * K) • W r) =
      (∑ r ∈ Finset.range (n + 2), PowerSeries.coeff r K • W r) -
        c • ∑ r ∈ Finset.range (n + 1), PowerSeries.coeff r K • W (r + 1) := by
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => lhs; rw [Finset.sum_range_succ']
  simp only [coeff_linearFactor_zero, coeff_linearFactor_succ]
  simp only [sub_smul, mul_smul]
  rw [Finset.sum_sub_distrib, Finset.smul_sum]
  abel

noncomputable def pairKernelMoment (K : PowerSeries RationalFunction) (a b : ℕ) :
    Polynomial (Polynomial Symmetric) →ₗ[RationalFunction] Symmetric :=
  Polynomial.lsum (fun i => Polynomial.lsum (fun j =>
    LinearMap.mulLeft RationalFunction
      (∑ r ∈ Finset.range (i + b + 1), PowerSeries.coeff r K •
        (signedElementaryInt RationalFunction ((i + b - r : ℕ) : ℤ) *
          signedElementaryInt RationalFunction ((j + a + r : ℕ) : ℤ)))))

theorem pairKernelMoment_monomial (K : PowerSeries RationalFunction) (a b i j : ℕ)
    (f : Symmetric) :
    pairKernelMoment K a b (Polynomial.monomial i (Polynomial.monomial j f)) =
      (∑ r ∈ Finset.range (i + b + 1), PowerSeries.coeff r K •
        (signedElementaryInt RationalFunction ((i + b - r : ℕ) : ℤ) *
          signedElementaryInt RationalFunction ((j + a + r : ℕ) : ℤ))) * f := by
  simp only [pairKernelMoment, Polynomial.lsum_apply, LinearMap.mulLeft_apply]
  rw [Polynomial.sum_monomial_index _ _ (Polynomial.sum_zero_index _)]
  rw [Polynomial.sum_monomial_index f _ (mul_zero _)]

theorem pairKernelMoment_linearFactor (c : RationalFunction)
    (K : PowerSeries RationalFunction) (a b : ℕ) (P : Polynomial (Polynomial Symmetric)) :
    pairKernelMoment ((1 - PowerSeries.C c * PowerSeries.X) * K) a (b + 1) P =
      pairKernelMoment K a (b + 1) P - c • pairKernelMoment K (a + 1) b P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, smul_add]
    abel
  | monomial i Q =>
    induction Q using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp only [map_add, hP, hQ, smul_add]
      abel
    | monomial j f =>
      rw [pairKernelMoment_monomial, pairKernelMoment_monomial, pairKernelMoment_monomial]
      have h := sum_coeff_linearFactor c K
        (fun r => (signedElementaryInt RationalFunction ((i + b + 1 - r : ℕ) : ℤ) *
          signedElementaryInt RationalFunction ((j + a + r : ℕ) : ℤ)) * f) (i + b)
      have he (r : ℕ) : i + b + 1 - (r + 1) = i + b - r := by omega
      have hj (r : ℕ) : j + a + (r + 1) = j + (a + 1) + r := by omega
      simp only [he, hj] at h
      simpa only [Finset.sum_mul, smul_mul_assoc, Nat.add_assoc] using h

theorem pairKernelMoment_sub (K L : PowerSeries RationalFunction)
    (a b : ℕ) (P : Polynomial (Polynomial Symmetric)) :
    pairKernelMoment (K - L) a b P = pairKernelMoment K a b P - pairKernelMoment L a b P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ]
    abel
  | monomial i Q =>
    induction Q using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp only [map_add, hP, hQ]
      abel
    | monomial j f =>
      rw [pairKernelMoment_monomial, pairKernelMoment_monomial, pairKernelMoment_monomial]
      simp only [map_sub, sub_smul, Finset.sum_sub_distrib, sub_mul]

theorem pairKernelMoment_C_mul (c : RationalFunction) (K : PowerSeries RationalFunction)
    (a b : ℕ) (P : Polynomial (Polynomial Symmetric)) :
    pairKernelMoment (PowerSeries.C c * K) a b P = c • pairKernelMoment K a b P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, smul_add]
  | monomial i Q =>
    induction Q using Polynomial.induction_on' with
    | add P Q hP hQ => simp only [map_add, hP, hQ, smul_add]
    | monomial j f =>
      rw [pairKernelMoment_monomial, pairKernelMoment_monomial]
      simp only [PowerSeries.coeff_C_mul, mul_smul]
      rw [← Finset.smul_sum, smul_mul_assoc]

theorem pairKernelMoment_balance (P : Polynomial (Polynomial Symmetric)) :
    pairKernelMoment macdonaldPairKernel 0 1 P -
        t • pairKernelMoment macdonaldPairKernel 1 0 P -
        (1 - t) • pairKernelMoment lowerPairKernel 0 1 P =
      t • (pairKernelMoment 1 0 1 P - pairKernelMoment 1 1 0 P) := by
  have h := congrArg (fun K => pairKernelMoment K 0 1 P) pairKernel_balance
  rw [pairKernelMoment_sub, pairKernelMoment_linearFactor, pairKernelMoment_C_mul,
    pairKernelMoment_C_mul] at h
  have h1 := pairKernelMoment_linearFactor 1 1 0 0 P
  simp only [map_one, one_mul, mul_one, zero_add, one_smul] at h1
  rw [h1] at h
  exact h

theorem pairKernelMoment_one_eq_sum (a b N : ℕ) (P : Polynomial (Polynomial Symmetric))
    (houter : ∀ i, N < i → P.coeff i = 0)
    (hinner : ∀ i j, N < j → (P.coeff i).coeff j = 0) :
    pairKernelMoment 1 a b P = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
      (signedElementaryInt RationalFunction ((i + b : ℕ) : ℤ) *
        signedElementaryInt RationalFunction ((j + a : ℕ) : ℤ)) * (P.coeff i).coeff j := by
  classical
  have ho : P.support ⊆ Finset.range (N + 1) := by
    intro i hi
    rw [Finset.mem_range]
    by_contra hn
    exact Polynomial.mem_support_iff.mp hi (houter i (by omega))
  let W (i j : ℕ) := ∑ r ∈ Finset.range (i + b + 1), PowerSeries.coeff r
    (1 : PowerSeries RationalFunction) •
      (signedElementaryInt RationalFunction ((i + b - r : ℕ) : ℤ) *
        signedElementaryInt RationalFunction ((j + a + r : ℕ) : ℤ))
  change P.sum (fun i Q => Q.sum (fun j f => W i j * f)) = _
  rw [Polynomial.sum_eq_of_subset (fun i Q => Q.sum (fun j f => W i j * f))
    (fun _ => Polynomial.sum_zero_index _) ho]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (P.coeff i).support ⊆ Finset.range (N + 1) := by
    intro j hj
    rw [Finset.mem_range]
    by_contra hn
    exact Polynomial.mem_support_iff.mp hj (hinner i j (by omega))
  rw [Polynomial.sum_eq_of_subset (fun j f => W i j * f) (fun _ => mul_zero _) hi]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  dsimp only [W]
  simp only [PowerSeries.coeff_one, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ite_true,
    Nat.sub_zero, Nat.add_zero]

theorem pairKernelMoment_one_symmetric (N : ℕ) (P : Polynomial (Polynomial Symmetric))
    (houter : ∀ i, N < i → P.coeff i = 0)
    (hinner : ∀ i j, N < j → (P.coeff i).coeff j = 0)
    (hsym : ∀ i j, (P.coeff i).coeff j = (P.coeff j).coeff i) :
    pairKernelMoment 1 0 1 P = pairKernelMoment 1 1 0 P := by
  rw [pairKernelMoment_one_eq_sum 0 1 N P houter hinner,
    pairKernelMoment_one_eq_sum 1 0 N P houter hinner, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hsym j i]
  simp only [Nat.add_zero]
  ring

theorem lowerAll_one_C_mul_raiseStar_zero (f g : Symmetric) :
    lowerAll 1 (MvPolynomial.C f * raiseStar 0 (MvPolynomial.C g)) =
      polynomialCoefficientContract RationalFunction Symmetric
        (fun r => macdonaldD (r : ℤ) g) (addOneMinusParameterAlphabet 0 f) := by
  have hg := DFunLike.congr_fun lowerTranslation_addMarked_zero g
  change lowerTranslation 0 (addMarked 0 g) =
    Polynomial.mapAlgHom (levelCoefficientInclusion 0) (addMAlphabet g) at hg
  change lowerAll 0 (lower 0 (MvPolynomial.C f * raiseStar 0 (MvPolynomial.C g))) = _
  rw [raiseStar_C, lower_eq_contract, map_mul, lowerTranslation_C, hg]
  change lowerAll 0
    (polynomialCoefficientContract RationalFunction (Level 0)
      (fun r => levelCoefficientInclusion 0 (signedElementaryInt RationalFunction (r : ℤ)))
      (Polynomial.mapAlgHom (levelCoefficientInclusion 0) (addOneMinusParameterAlphabet 0 f) *
        Polynomial.mapAlgHom (levelCoefficientInclusion 0) (addMAlphabet g))) = _
  rw [← map_mul, ← polynomialCoefficientContract_map RationalFunction Symmetric (Level 0)
    (levelCoefficientInclusion 0)]
  rw [levelCoefficientInclusion_apply]
  change (MvPolynomial.C (polynomialCoefficientContract RationalFunction Symmetric
    (fun r => signedElementaryInt RationalFunction (r : ℤ))
      (addOneMinusParameterAlphabet 0 f * addMAlphabet g)) : Level 0).coeff 0 = _
  rw [MvPolynomial.coeff_C, ite_eq_left rfl]
  rw [polynomialCoefficientContract_mul]
  apply congrArg (fun c : ℕ → Symmetric =>
    polynomialCoefficientContract RationalFunction Symmetric c (addOneMinusParameterAlphabet 0 f))
  funext r
  change polynomialCoefficientContract RationalFunction Symmetric
      (fun j => signedElementaryInt RationalFunction ((j + r : ℕ) : ℤ)) (addMAlphabet g) =
    polynomialCoefficientContract RationalFunction Symmetric
      (fun j => signedElementaryInt RationalFunction ((r : ℤ) + j)) (addMAlphabet g)
  apply congrArg (fun c : ℕ → Symmetric =>
    polynomialCoefficientContract RationalFunction Symmetric c (addMAlphabet g))
  funext j
  congr 1
  omega

noncomputable def pairMAlphabet :
    Symmetric →ₐ[RationalFunction] Polynomial (Polynomial Symmetric) :=
  (Polynomial.mapAlgHom addMAlphabet).comp addMAlphabet

theorem pairMAlphabet_coeff_symm (f : Symmetric) (i j : ℕ) :
    ((pairMAlphabet f).coeff i).coeff j = ((pairMAlphabet f).coeff j).coeff i := by
  simp only [pairMAlphabet, AlgHom.comp_apply, Polynomial.coeff_mapAlgHom_apply,
    coeff_addMAlphabet, starPerp_apply]
  exact perp_commute RationalFunction (starScale (elementary RationalFunction j))
    (starScale (elementary RationalFunction i)) f

theorem pairKernelMoment_one_pairMAlphabet {f : Symmetric} {N : ℕ}
    (hf : IsHomogeneous f N) :
    pairKernelMoment 1 0 1 (pairMAlphabet f) = pairKernelMoment 1 1 0 (pairMAlphabet f) := by
  have houter (i : ℕ) (hi : N < i) : (pairMAlphabet f).coeff i = 0 := by
    simp only [pairMAlphabet, AlgHom.comp_apply, Polynomial.coeff_mapAlgHom_apply]
    rw [coeff_addMAlphabet_eq_zero_of_degree_lt hf i hi, map_zero]
  have hinner (i j : ℕ) (hj : N < j) : ((pairMAlphabet f).coeff i).coeff j = 0 := by
    simp only [pairMAlphabet, AlgHom.comp_apply, Polynomial.coeff_mapAlgHom_apply]
    have hi : IsHomogeneous ((addMAlphabet f).coeff i) (N - i) := by
      rw [coeff_addMAlphabet]
      exact starPerp_isHomogeneous (elementary_isHomogeneous RationalFunction i) hf
    exact coeff_addMAlphabet_eq_zero_of_degree_lt hi j (by omega)
  exact pairKernelMoment_one_symmetric N (pairMAlphabet f) houter hinner
    (pairMAlphabet_coeff_symm f)

noncomputable def pairKernelAt (K : PowerSeries RationalFunction) :
    PowerSeries (Polynomial Symmetric) :=
  PowerSeries.rescale Polynomial.X (PowerSeries.map
    (algebraMap RationalFunction (Polynomial Symmetric)) K)

theorem pairKernelAt_coeff (K : PowerSeries RationalFunction) (r : ℕ) :
    PowerSeries.coeff r (pairKernelAt K) =
      Polynomial.monomial r (algebraMap RationalFunction Symmetric (PowerSeries.coeff r K)) := by
  simp only [pairKernelAt, PowerSeries.coeff_rescale, PowerSeries.coeff_map]
  change Polynomial.X ^ r * Polynomial.C
    (algebraMap RationalFunction Symmetric (PowerSeries.coeff r K)) = _
  rw [mul_comm, Polynomial.C_mul_X_pow_eq_monomial]

theorem addOneMinusParameter_vertexExteriorSeries :
    PowerSeries.map (addOneMinusParameterAlphabet 0).toRingHom
        (vertexExteriorSeries RationalFunction) =
      PowerSeries.map Polynomial.C (vertexExteriorSeries RationalFunction) *
        pairKernelAt lowerPairKernel := by
  have hh : geometricElementaryHom 1 = AlgHom.id RationalFunction Symmetric := by
    apply power_algHom_ext
    intro k
    have hk : 1 - q ^ (k : ℕ) ≠ 0 := by
      simpa only [show parameter 0 = q from rfl] using
        one_sub_parameter_pow_ne_zero 0 k k.property
    rw [geometricElementaryHom_powerSum, Nat.one_mul, mul_inv_cancel₀ hk, one_smul]
    rfl
  have hs : PowerSeries.map (geometricElementaryHom 1).toRingHom
      (elementarySeries RationalFunction) = elementarySeries RationalFunction := by
    rw [hh]
    exact congrFun PowerSeries.map_id _
  have h := congrArg (PowerSeries.rescale (-1 : Polynomial Symmetric))
    (addOneMinusParameter_geometricSeries 1)
  rw [hs, pow_one] at h
  have hleft : PowerSeries.rescale (-1 : Polynomial Symmetric)
      (PowerSeries.map (addOneMinusParameterAlphabet 0).toRingHom (elementarySeries RationalFunction)) =
      PowerSeries.map (addOneMinusParameterAlphabet 0).toRingHom
        (vertexExteriorSeries RationalFunction) := by
    rw [vertexExteriorSeries_eq_rescale, ← PowerSeries.rescale_map]
    simp only [map_neg, map_one]
  have hbase : PowerSeries.rescale (-1 : Polynomial Symmetric)
      (PowerSeries.map Polynomial.C (elementarySeries RationalFunction)) =
      PowerSeries.map Polynomial.C (vertexExteriorSeries RationalFunction) := by
    rw [vertexExteriorSeries_eq_rescale, ← PowerSeries.rescale_map]
    simp only [map_neg, map_one]
  rw [hleft, map_mul, map_mul, hbase] at h
  have hfactor : PowerSeries.rescale (-1 : Polynomial Symmetric)
      (1 + PowerSeries.C Polynomial.X * PowerSeries.X) =
      1 - PowerSeries.C Polynomial.X * PowerSeries.X := by
    rw [map_add, map_one, map_mul,
      FiniteKernel.rescale_constant (A := Polynomial Symmetric) (-1) Polynomial.X,
      PowerSeries.rescale_neg_one_X (A := Polynomial Symmetric)]
    ring
  have hgeom : PowerSeries.rescale (-1 : Polynomial Symmetric)
      (geometricUnit (-algebraMap RationalFunction (Polynomial Symmetric) q * Polynomial.X) :
        PowerSeries (Polynomial Symmetric)) =
      (geometricUnit (algebraMap RationalFunction (Polynomial Symmetric) q * Polynomial.X) :
        PowerSeries (Polynomial Symmetric)) := by
    rw [FiniteKernel.rescale_geometricUnit (A := Polynomial Symmetric) (-1)
      (-algebraMap RationalFunction (Polynomial Symmetric) q * Polynomial.X)]
    exact congrArg (fun a : Polynomial Symmetric =>
      (geometricUnit a : PowerSeries (Polynomial Symmetric))) (by ring)
  rw [hfactor, hgeom] at h
  rw [pairKernelAt, lowerPairKernel, map_mul, map_sub, map_one, PowerSeries.map_X,
    map_geometricUnit (R := RationalFunction) (B := Polynomial Symmetric)
      (algebraMap RationalFunction (Polynomial Symmetric)) q,
    map_mul, map_sub, map_one, PowerSeries.rescale_X (Polynomial.X : Polynomial Symmetric),
    FiniteKernel.rescale_geometricUnit (A := Polynomial Symmetric) Polynomial.X
      (algebraMap RationalFunction (Polynomial Symmetric) q)]
  simpa only [mul_assoc, mul_comm (Polynomial.X : Polynomial Symmetric)
    (algebraMap RationalFunction (Polynomial Symmetric) q)] using h

theorem addM_vertexExteriorSeries :
    PowerSeries.map addMAlphabet.toRingHom (vertexExteriorSeries RationalFunction) =
      PowerSeries.map Polynomial.C (vertexExteriorSeries RationalFunction) *
        pairKernelAt macdonaldPairKernel := by
  let Q := algebraMap RationalFunction (Polynomial Symmetric) q
  let T := algebraMap RationalFunction (Polynomial Symmetric) t
  let V := virtualAlphabetEvaluation RationalFunction (Polynomial Symmetric) q
    ({()} : Finset Unit) (fun _ => T * Polynomial.X)
  have hm : addMAlphabet = powerEvaluationSum RationalFunction (Polynomial Symmetric)
      (addOneMinusParameterAlphabet 0) V := by
    apply power_algHom_ext
    intro k
    simp only [powerEvaluationSum_powerSum, addMAlphabet_powerSum,
      addOneMinusParameterAlphabet_powerSum, V, virtualAlphabetEvaluation_powerSum,
      Finset.sum_singleton, show parameter 0 = q from rfl, T,
      plethysticDenominator, Algebra.smul_def, mul_pow, map_sub, map_one, map_mul, map_pow]
    ring
  have hv : PowerSeries.map V.toRingHom (vertexExteriorSeries RationalFunction) =
      (1 - PowerSeries.C (Q * (T * Polynomial.X)) * PowerSeries.X) *
        (geometricUnit (T * Polynomial.X) : PowerSeries (Polynomial Symmetric)) := by
    simp only [V, map_virtualAlphabetEvaluation_vertexExteriorSeries,
      geometricRatio, geometricFactors, geometricProductInverse, Finset.prod_singleton]
    rfl
  have hmul (K L : PowerSeries RationalFunction) :
      pairKernelAt (K * L) = pairKernelAt K * pairKernelAt L := by
    simp only [pairKernelAt, map_mul]
  have hlin : pairKernelAt (1 - PowerSeries.C (q * t) * PowerSeries.X) =
      1 - PowerSeries.C (Q * (T * Polynomial.X)) * PowerSeries.X := by
    rw [pairKernelAt, map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X,
      map_sub, map_one, map_mul,
      FiniteKernel.rescale_constant (A := Polynomial Symmetric) Polynomial.X
        (algebraMap RationalFunction (Polynomial Symmetric) (q * t)),
      PowerSeries.rescale_X (Polynomial.X : Polynomial Symmetric)]
    have hscalar : algebraMap RationalFunction (Polynomial Symmetric) (q * t) * Polynomial.X =
        Q * (T * Polynomial.X) := by
      dsimp only [Q, T]
      rw [map_mul, mul_assoc]
    calc
      _ = 1 - PowerSeries.C
          (algebraMap RationalFunction (Polynomial Symmetric) (q * t) * Polynomial.X) *
            PowerSeries.X := by
              rw [map_mul (PowerSeries.C : Polynomial Symmetric →+* PowerSeries (Polynomial Symmetric))
                (algebraMap RationalFunction (Polynomial Symmetric) (q * t)) Polynomial.X]
              ring
      _ = _ := by rw [hscalar]
  have hgeom : pairKernelAt (geometricUnit t : PowerSeries RationalFunction) =
      (geometricUnit (T * Polynomial.X) : PowerSeries (Polynomial Symmetric)) := by
    rw [pairKernelAt, map_geometricUnit (R := RationalFunction) (B := Polynomial Symmetric)
      (algebraMap RationalFunction (Polynomial Symmetric)) t,
      FiniteKernel.rescale_geometricUnit (A := Polynomial Symmetric) Polynomial.X
        (algebraMap RationalFunction (Polynomial Symmetric) t)]
    exact congrArg (fun a : Polynomial Symmetric =>
      (geometricUnit a : PowerSeries (Polynomial Symmetric))) (mul_comm _ _)
  have hK : pairKernelAt macdonaldPairKernel = pairKernelAt lowerPairKernel *
      ((1 - PowerSeries.C (Q * (T * Polynomial.X)) * PowerSeries.X) *
        (geometricUnit (T * Polynomial.X) : PowerSeries (Polynomial Symmetric))) := by
    rw [macdonaldPairKernel, hmul, hmul, hlin, hgeom, mul_assoc]
  rw [hm, vertexExteriorSeries_powerEvaluationSum, addOneMinusParameter_vertexExteriorSeries,
    hv, hK, mul_assoc]

theorem translate_signedElementary_of_series
    (φ : Symmetric →ₐ[RationalFunction] Polynomial Symmetric) (K : PowerSeries RationalFunction)
    (hφ : PowerSeries.map φ.toRingHom (vertexExteriorSeries RationalFunction) =
      PowerSeries.map Polynomial.C (vertexExteriorSeries RationalFunction) * pairKernelAt K)
    (n : ℕ) :
    φ (signedElementaryInt RationalFunction (n : ℤ)) =
      ∑ r ∈ Finset.range (n + 1), Polynomial.monomial r
        (PowerSeries.coeff r K • signedElementaryInt RationalFunction ((n - r : ℕ) : ℤ)) := by
  have h := congrArg (PowerSeries.coeff n) hφ
  calc
    _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        Polynomial.C (signedElementaryInt RationalFunction (p.1 : ℤ)) *
          Polynomial.monomial p.2 (algebraMap RationalFunction Symmetric (PowerSeries.coeff p.2 K)) := by
      simpa only [PowerSeries.coeff_map, vertexExteriorSeries, PowerSeries.coeff_mk,
        PowerSeries.coeff_mul, pairKernelAt_coeff, signedElementaryInt_natCast,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h
    _ = _ := by
      rw [← Finset.Nat.sum_antidiagonal_swap,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro r _
      simp only [Prod.swap_prod_mk, Polynomial.C_mul_monomial]
      congr 1
      rw [Algebra.smul_def]
      ring

theorem addOneMinusParameter_signedElementary_eq_sum (n : ℕ) :
    addOneMinusParameterAlphabet 0 (signedElementaryInt RationalFunction (n : ℤ)) =
      ∑ r ∈ Finset.range (n + 1), Polynomial.monomial r
        (PowerSeries.coeff r lowerPairKernel •
          signedElementaryInt RationalFunction ((n - r : ℕ) : ℤ)) :=
  translate_signedElementary_of_series _ _ addOneMinusParameter_vertexExteriorSeries n

theorem addM_signedElementary_eq_sum (n : ℕ) :
    addMAlphabet (signedElementaryInt RationalFunction (n : ℤ)) =
      ∑ r ∈ Finset.range (n + 1), Polynomial.monomial r
        (PowerSeries.coeff r macdonaldPairKernel •
          signedElementaryInt RationalFunction ((n - r : ℕ) : ℤ)) :=
  translate_signedElementary_of_series _ _ addM_vertexExteriorSeries n

theorem pairKernelMoment_monomial_left (K : PowerSeries RationalFunction)
    (a b i : ℕ) (Q : Polynomial Symmetric) :
    pairKernelMoment K a b (Polynomial.monomial i Q) =
      ∑ r ∈ Finset.range (i + b + 1), PowerSeries.coeff r K •
        (signedElementaryInt RationalFunction ((i + b - r : ℕ) : ℤ) *
          polynomialCoefficientContract RationalFunction Symmetric
            (fun j => signedElementaryInt RationalFunction ((j + a + r : ℕ) : ℤ)) Q) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, mul_add, smul_add, Finset.sum_add_distrib]
  | monomial j f =>
    rw [pairKernelMoment_monomial]
    simp only [polynomialCoefficientContract_monomial, Finset.sum_mul, smul_mul_assoc, mul_assoc]

theorem pairKernelMoment_monomial_addM (K : PowerSeries RationalFunction)
    (a b i : ℕ) (g : Symmetric) :
    pairKernelMoment K a b (Polynomial.monomial i (addMAlphabet g)) =
      ∑ r ∈ Finset.range (i + b + 1), PowerSeries.coeff r K •
        (signedElementaryInt RationalFunction ((i + b - r : ℕ) : ℤ) *
          macdonaldD ((a + r : ℕ) : ℤ) g) := by
  rw [pairKernelMoment_monomial_left]
  apply Finset.sum_congr rfl
  intro r _
  congr 2
  change polynomialCoefficientContract RationalFunction Symmetric
      (fun j => signedElementaryInt RationalFunction ((j + a + r : ℕ) : ℤ)) (addMAlphabet g) =
    polynomialCoefficientContract RationalFunction Symmetric
      (fun j => signedElementaryInt RationalFunction (((a + r : ℕ) : ℤ) + j)) (addMAlphabet g)
  apply congrArg (fun c : ℕ → Symmetric =>
    polynomialCoefficientContract RationalFunction Symmetric c (addMAlphabet g))
  funext j
  congr 1
  omega

theorem macdonaldD_contract_eq_pairKernelMoment (a b : ℕ) (P : Polynomial Symmetric) :
    macdonaldD (a : ℤ)
        (polynomialCoefficientContract RationalFunction Symmetric
          (fun i => signedElementaryInt RationalFunction ((b + i : ℕ) : ℤ)) P) =
      pairKernelMoment macdonaldPairKernel a b (Polynomial.mapAlgHom addMAlphabet P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial i g =>
    simp only [polynomialCoefficientContract_monomial, Polynomial.coe_mapAlgHom,
      Polynomial.map_monomial, AlgHom.coe_toRingHom]
    rw [pairKernelMoment_monomial_addM]
    change vertexOperator RationalFunction denominatorUnit (a : ℤ)
      (signedElementaryInt RationalFunction ((b + i : ℕ) : ℤ) * g) = _
    rw [vertexOperator_mul]
    change polynomialCoefficientContract RationalFunction Symmetric
      (fun r => macdonaldD ((a : ℤ) + r) g)
        (addMAlphabet (signedElementaryInt RationalFunction ((b + i : ℕ) : ℤ))) = _
    rw [addM_signedElementary_eq_sum, Nat.add_comm b i]
    simp only [map_sum, polynomialCoefficientContract_monomial]
    apply Finset.sum_congr rfl
    intro r _
    have he : (a : ℤ) + r = ((a + r : ℕ) : ℤ) := by omega
    rw [he, Algebra.smul_def, Algebra.smul_def]
    ring

theorem macdonaldD_comp_eq_pairKernelMoment (a b : ℕ) (f : Symmetric) :
    macdonaldD (a : ℤ) (macdonaldD (b : ℤ) f) =
      pairKernelMoment macdonaldPairKernel a b (pairMAlphabet f) :=
  macdonaldD_contract_eq_pairKernelMoment a b (addMAlphabet f)

theorem lowerAll_one_contract_raised_eq_pairKernelMoment (P : Polynomial Symmetric) :
    lowerAll 1 (polynomialCoefficientContract RationalFunction (Level 1)
      (fun i => MvPolynomial.C (signedElementaryInt RationalFunction ((i + 1 : ℕ) : ℤ)))
        (Polynomial.mapAlgHom (addMarked 0) P)) =
      pairKernelMoment lowerPairKernel 0 1 (Polynomial.mapAlgHom addMAlphabet P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial i g =>
    simp only [Polynomial.coe_mapAlgHom, Polynomial.map_monomial, polynomialCoefficientContract_monomial,
      AlgHom.coe_toRingHom]
    rw [pairKernelMoment_monomial_addM]
    have h := lowerAll_one_C_mul_raiseStar_zero
      (signedElementaryInt RationalFunction ((i + 1 : ℕ) : ℤ)) g
    rw [raiseStar_C] at h
    rw [h, addOneMinusParameter_signedElementary_eq_sum]
    simp only [map_sum, polynomialCoefficientContract_monomial]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Nat.zero_add]
    rw [Algebra.smul_def, Algebra.smul_def]
    ring

theorem lowerTranslation_raiseStar_twice_zero :
    (lowerTranslation 1).comp ((raiseStar 1).comp (addMarked 0)) =
      (Polynomial.mapAlgHom (addMarked 0)).comp addMAlphabet := by
  apply power_algHom_ext
  intro k
  have h0 : lowerVariable 1 (0 : Fin 2) =
      Polynomial.C (MvPolynomial.X (0 : Fin 1)) := rfl
  have h1 : lowerVariable 1 (1 : Fin 2) = Polynomial.X := rfl
  simp only [AlgHom.comp_apply, addMarked_powerSum, map_add, map_smul, map_pow,
    raiseStar_C, raiseStar_X, Fin.succ_zero_eq_one, lowerTranslation_C, lowerTranslation_X,
    h0, h1, lowerCoefficientTranslation, addOneMinusParameterAlphabet_powerSum,
    Polynomial.coe_mapAlgHom, Polynomial.map_C,
    Polynomial.map_X, addMAlphabet_powerSum,
    AlgHom.coe_toRingHom, levelCoefficientInclusion_apply,
    show parameter 0 = q from rfl, plethysticDenominator]
  simp only [Algebra.smul_def, Polynomial.algebraMap_apply, map_sub, map_one, map_mul, map_pow]
  let _ : CommRing (Polynomial (Level 1)) := @Polynomial.commRing (Level 1) inferInstance
  let Q := algebraMap RationalFunction (Level 1) q
  let T := algebraMap RationalFunction (Level 1) t
  have hq : (Polynomial.C (Q ^ (k : ℕ) - 1) : Polynomial (Level 1)) =
      -Polynomial.C (1 - Q ^ (k : ℕ)) := by
    calc
      _ = Polynomial.C (-(1 - Q ^ (k : ℕ))) := congrArg Polynomial.C (by ring)
      _ = _ := map_neg (Polynomial.C : Level 1 →+* Polynomial (Level 1)) _
  have ht : (Polynomial.C (1 - T ^ (k : ℕ)) : Polynomial (Level 1)) =
      1 - Polynomial.C T ^ (k : ℕ) := by
    rw [map_sub (Polynomial.C : Level 1 →+* Polynomial (Level 1)) 1 (T ^ (k : ℕ)),
      map_one (Polynomial.C : Level 1 →+* Polynomial (Level 1)),
      map_pow (Polynomial.C : Level 1 →+* Polynomial (Level 1)) T (k : ℕ)]
  rw [hq, ht]
  ring

theorem lowerAll_two_last_mul_raiseStar_twice_eq_pairKernelMoment (f : Symmetric) :
    lowerAll 2 (MvPolynomial.X (Fin.last 1) *
      raiseStar 1 (raiseStar 0 (MvPolynomial.C f))) =
        pairKernelMoment lowerPairKernel 0 1 (pairMAlphabet f) := by
  have ht := DFunLike.congr_fun lowerTranslation_raiseStar_twice_zero f
  change lowerTranslation 1 (raiseStar 1 (addMarked 0 f)) =
    Polynomial.mapAlgHom (addMarked 0) (addMAlphabet f) at ht
  change lowerAll 1 (lower 1 (MvPolynomial.X (Fin.last 1) *
    raiseStar 1 (raiseStar 0 (MvPolynomial.C f)))) = _
  rw [raiseStar_C, lower_eq_contract, map_mul, lowerTranslation_X, ht]
  have hl : lowerVariable 1 (Fin.last 1) = Polynomial.X := rfl
  rw [hl]
  have hp (P : Polynomial (Level 1)) : Polynomial.X * P = P * Polynomial.X ^ 1 := by
    rw [pow_one, mul_comm]
  rw [hp, polynomialCoefficientContract_mul_X_pow]
  exact lowerAll_one_contract_raised_eq_pairKernelMoment (addMAlphabet f)

theorem lowerAll_two_last_mul_raiseStar_twice_balance {f : Symmetric} {N : ℕ}
    (hf : IsHomogeneous f N) :
    (1 - t) • lowerAll 2 (MvPolynomial.X (Fin.last 1) *
        raiseStar 1 (raiseStar 0 (MvPolynomial.C f))) =
      D0 (macdonaldD 1 f) - t • macdonaldD 1 (D0 f) := by
  have h := pairKernelMoment_balance (pairMAlphabet f)
  rw [pairKernelMoment_one_pairMAlphabet hf, sub_self, smul_zero,
    ← lowerAll_two_last_mul_raiseStar_twice_eq_pairKernelMoment,
    ← macdonaldD_comp_eq_pairKernelMoment 0 1,
    ← macdonaldD_comp_eq_pairKernelMoment 1 0] at h
  exact (sub_eq_zero.mp h).symm

theorem lowerAll_one_rankZHat_X_zero_raiseStar (f : Symmetric) :
    lowerAll 1 (rankZHat 0
      (MvPolynomial.X (0 : Fin 1) * raiseStar 0 (MvPolynomial.C f))) =
      (1 / (t * (1 - q))) •
        (D0 (macdonaldD 1 f) - lowerAll 2
          (MvPolynomial.X (Fin.last 1) * raiseStar 1 (raiseStar 0 (MvPolynomial.C f)))) := by
  rw [rankZHat, pow_zero, map_smul]
  simp only [inverseHeckeWord, inverseHeckePrefix, LinearMap.id_apply, raiseLowerCommutator]
  change (1 / (t * (1 - q))) • lowerAll 1
    (raiseStar 0 (lower 0 (MvPolynomial.X (0 : Fin 1) *
        raiseStar 0 (MvPolynomial.C f))) -
      lower 1 (raiseStar 1 (MvPolynomial.X (0 : Fin 1) *
        raiseStar 0 (MvPolynomial.C f)))) = _
  rw [map_sub]
  have hl : lower 0 (MvPolynomial.X (0 : Fin 1) *
      raiseStar 0 (MvPolynomial.C f)) = MvPolynomial.C (macdonaldD 1 f) := by
    rw [raiseStar_C]
    simpa only [pow_one, Nat.cast_one] using lower_X_pow_addMarked_zero 1 f
  rw [hl]
  have hD : lowerAll 1 (raiseStar 0 (MvPolynomial.C (macdonaldD 1 f))) =
      D0 (macdonaldD 1 f) := by
    simpa only [pow_zero, one_mul, Nat.cast_zero, D0] using
      lowerAll_one_X_pow_raiseStar 0 (macdonaldD 1 f)
  rw [hD, map_mul, raiseStar_X]
  rfl

theorem lowerAll_one_rankC_raiseStar (f : Symmetric) :
    lowerAll 1 (rankC 0 (raiseStar 0 (MvPolynomial.C f))) =
      macdonaldD 1 f - (1 / (t * (1 - q))) •
        (D0 (macdonaldD 1 f) - lowerAll 2
          (MvPolynomial.X (Fin.last 1) * raiseStar 1 (raiseStar 0 (MvPolynomial.C f)))) := by
  rw [rankC, map_sub, lowerAll_one_rankZHat_X_zero_raiseStar]
  have h := lowerAll_one_X_pow_raiseStar 1 f
  simpa only [pow_one, Nat.cast_one] using congrArg
    (fun z => z - (1 / (t * (1 - q))) •
      (D0 (macdonaldD 1 f) - lowerAll 2
        (MvPolynomial.X (Fin.last 1) * raiseStar 1 (raiseStar 0 (MvPolynomial.C f))))) h

theorem scaled_lowerAll_one_rankC_raiseStar {f : Symmetric} {N : ℕ}
    (hf : IsHomogeneous f N) :
    M • lowerAll 1 (rankC 0 (raiseStar 0 (MvPolynomial.C f))) =
      M • macdonaldD 1 f + D0 (macdonaldD 1 f) - macdonaldD 1 (D0 f) := by
  have ht : t ≠ 0 := parameter_ne_zero 1
  have hq : 1 - q ≠ 0 := by
    simpa only [q, pow_one] using one_sub_parameter_pow_ne_zero 0 1 Nat.zero_lt_one
  have hc : M * (1 / (t * (1 - q))) = t⁻¹ * (1 - t) := by
    rw [M]
    field_simp [ht, hq]
  have hA := lowerAll_two_last_mul_raiseStar_twice_balance hf
  have hb : (1 - t) • (D0 (macdonaldD 1 f) - lowerAll 2
      (MvPolynomial.X (Fin.last 1) * raiseStar 1 (raiseStar 0 (MvPolynomial.C f)))) =
      t • (macdonaldD 1 (D0 f) - D0 (macdonaldD 1 f)) := by
    rw [smul_sub, hA, sub_smul, one_smul, smul_sub]
    abel
  rw [lowerAll_one_rankC_raiseStar, smul_sub, smul_smul, hc, mul_smul, hb,
    smul_smul, inv_mul_cancel₀ ht, one_smul]
  abel

theorem lowerAll_one_rankC_raiseStar_commutator {f : Symmetric} {N : ℕ}
    (hf : IsHomogeneous f N) :
    lowerAll 1 (rankC 0 (raiseStar 0 (MvPolynomial.C f))) =
      macdonaldD 1 f + M⁻¹ •
        (D0 (macdonaldD 1 f) - macdonaldD 1 (D0 f)) := by
  have h := congrArg (fun z : Symmetric => M⁻¹ • z)
    (scaled_lowerAll_one_rankC_raiseStar hf)
  simpa only [smul_smul, inv_mul_cancel₀ M_ne_zero, one_smul, smul_add, smul_sub,
    add_sub_assoc] using h

theorem scaled_piConjugateD_one_of_isHomogeneous {f : Symmetric} {N : ℕ}
    (hf : IsHomogeneous f N) (hN : 0 < N) :
    M • macdonaldPi (macdonaldD 1 (macdonaldPi.symm f)) =
      M • macdonaldD 1 f + D0 (macdonaldD 1 f) - macdonaldD 1 (D0 f) := by
  have h := D0_thetaElementary_succ_commutator 0 hf hN
  simp only [Nat.zero_add, elementary_zero, map_one, one_mul] at h
  have hM := congrArg (fun z : Symmetric => M • z) h
  have hs : M • (D0 (thetaElementary 1 f) - thetaElementary 1 (D0 f)) =
      D0 (M • thetaElementary 1 f) - M • thetaElementary 1 (D0 f) := by
    rw [smul_sub, map_smul]
  rw [hs, scaled_thetaElementary_one_all, scaled_thetaElementary_one_all, map_add] at hM
  have he := macdonaldD_commutator_elementary_one 0 f
  change D0 (elementary RationalFunction 1 * f) -
    elementary RationalFunction 1 * D0 f = M • macdonaldD 1 f at he
  rw [← he]
  exact hM.symm.trans (by abel)

theorem lowerAll_one_rankC_raiseStar_eq_piConjugateD {f : Symmetric} {N : ℕ}
    (hf : IsHomogeneous f N) (hN : 0 < N) :
    lowerAll 1 (rankC 0 (raiseStar 0 (MvPolynomial.C f))) =
      macdonaldPi (macdonaldD 1 (macdonaldPi.symm f)) := by
  have h := (scaled_lowerAll_one_rankC_raiseStar hf).trans
    (scaled_piConjugateD_one_of_isHomogeneous hf hN).symm
  have h' := congrArg (fun z : Symmetric => M⁻¹ • z) h
  simpa only [smul_smul, inv_mul_cancel₀ M_ne_zero, one_smul] using h'

end LeanSF.CoefficientField.DyckPolynomial
