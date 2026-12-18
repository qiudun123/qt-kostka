module

public import SymmetricFunctions.FundamentalWords
public import SymmetricFunctions.SignedLetterWeight
public import SymmetricFunctions.MonotoneFiniteFiberUniqueness
public import Mathlib.Algebra.MvPolynomial.Basic
public import SymmetricFunctions.SubsetUnitriangular
public import SymmetricFunctions.ParameterMatrixSpecialization
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## FundamentalPolynomials -/

section

open LeanSF LeanSF.FundamentalWords LeanSF.SignedAlphabet

@[expose] public section

namespace LeanSF.FundamentalPolynomials

theorem negative_isSigned_iff {n : ℕ} {α : Type*} [LinearOrder α]
    (S : Finset (Fin (n - 1))) (w : Fin n → α) :
    IsSigned S (negative ∘ w) ↔ IsOrdinary Sᶜ w := by
  classical
  rw [isSigned_iff_adjacent, isOrdinary_iff_adjacent]
  apply forall_congr'
  intro i
  simp only [Function.comp_apply, negative, IsNegative, Prod.Lex.toLex_le_toLex,
    toLex_inj, Prod.mk.injEq, and_true, Finset.mem_compl]
  by_cases hi : i ∈ S <;> by_cases he : w (FiniteWordAdjacency.left i) =
      w (FiniteWordAdjacency.right i) <;>
    simp [hi, he, le_iff_lt_or_eq]

noncomputable def fundamental (R : Type*) [CommRing R] (n N : ℕ)
    (S : Finset (Fin (n - 1))) : MvPolynomial (Fin N) R := by
  classical
  exact ∑ w : Fin n → Fin N, if IsOrdinary S w then ∏ i, MvPolynomial.X (w i) else 0

noncomputable def signedFundamental (R : Type*) [CommRing R] (rho : R) (n N : ℕ)
    (S : Finset (Fin (n - 1))) : MvPolynomial (Fin N) R := by
  classical
  letI := SignedAlphabet.fintype (Fin N)
  exact ∑ w : Fin n → Letter (Fin N), if IsSigned S w then ∏ i, weight rho (w i) else 0

theorem signedFundamental_zero (R : Type*) [CommRing R] (n N : ℕ)
    (S : Finset (Fin (n - 1))) :
    signedFundamental R 0 n N S = (-1) ^ n * fundamental R n N Sᶜ := by
  classical
  let _ := SignedAlphabet.fintype (Fin N)
  let negWord : (Fin n → Fin N) → (Fin n → Letter (Fin N)) := fun w => negative ∘ w
  have hinj : Function.Injective negWord := by
    intro w v h
    exact funext (fun i => congrArg value (congrFun h i))
  have hsum :
      (∑ w : Fin n → Fin N,
        if IsOrdinary Sᶜ w then ∏ i, weight (0 : R) (negative (w i)) else 0) =
      (∑ w : Fin n → Letter (Fin N),
        if IsSigned S w then ∏ i, weight (0 : R) (w i) else 0) := by
    apply Fintype.sum_of_injective negWord hinj
    · intro w hw
      by_cases hs : IsSigned S w
      · rw [ite_eq_left hs]
        have hex : ∃ i, ¬ IsNegative (w i) := by
          by_contra h
          push Not at h
          apply hw
          refine ⟨value ∘ w, funext fun i => ?_⟩
          change toLex ((ofLex (w i)).1, false) = w i
          have hi := h i
          change (ofLex (w i)).2 = false at hi
          rw [← hi]
          exact toLex_ofLex _
        obtain ⟨i, hi⟩ := hex
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        have hs : (ofLex (w i)).2 = true := by
          change ¬ (ofLex (w i)).2 = false at hi
          exact Bool.eq_true_of_not_eq_false hi
        simp [weight, hs]
      · exact ite_eq_right hs
    · intro w
      simp only [negWord, negative_isSigned_iff, Function.comp_apply]
  unfold signedFundamental
  rw [← hsum]
  unfold fundamental
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : IsOrdinary Sᶜ w
  · simp only [ite_eq_left hw, weight_negative, Finset.prod_neg,
      Finset.card_univ, Fintype.card_fin]
  · simp only [ite_eq_right hw, mul_zero]

end LeanSF.FundamentalPolynomials

end

/-! ## FundamentalRunExponents -/

section

/-! Canonical run words and their exact coefficients in finite fundamental polynomials. -/

@[expose] public section

namespace LeanSF.FundamentalPolynomials

open FiniteWordAdjacency FundamentalWords

variable {n N : ℕ}

noncomputable def prefixCuts (T : Finset (Fin (n - 1))) (i : Fin n) : Finset (Fin (n - 1)) := by
  classical
  exact T.filter (fun j => j.val < i.val)

theorem mem_prefixCuts (T : Finset (Fin (n - 1))) (i : Fin n) (j : Fin (n - 1)) :
    j ∈ prefixCuts T i ↔ j ∈ T ∧ j.val < i.val := by
  classical
  exact Finset.mem_filter

noncomputable def runWord (hnN : n ≤ N) (T : Finset (Fin (n - 1))) : Fin n → Fin N :=
  fun i => ⟨(prefixCuts T i).card, by
    have hcard : (prefixCuts T i).card ≤ T.card :=
      Finset.card_le_card (fun j hj => (mem_prefixCuts T i j).mp hj |>.1)
    have htotal := Finset.card_le_univ T
    simp only [Fintype.card_fin] at htotal
    have hi := i.isLt
    omega⟩

theorem runWord_monotone (hnN : n ≤ N) (T : Finset (Fin (n - 1))) :
    Monotone (runWord hnN T) := by
  intro i j hij
  apply Finset.card_le_card
  intro k hk
  rw [mem_prefixCuts] at hk ⊢
  exact ⟨hk.1, lt_of_lt_of_le hk.2 hij⟩

theorem prefixCuts_right (T : Finset (Fin (n - 1))) (i : Fin (n - 1)) :
    prefixCuts T (right i) =
      if i ∈ T then insert i (prefixCuts T (left i)) else prefixCuts T (left i) := by
  classical
  ext j
  by_cases hi : i ∈ T
  · rw [ite_eq_left hi, Finset.mem_insert, mem_prefixCuts, mem_prefixCuts]
    change (j ∈ T ∧ j.val < i.val + 1) ↔ j = i ∨ j ∈ T ∧ j.val < i.val
    by_cases hji : j = i
    · subst j
      simp [hi]
    · have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
      simp only [hji, false_or]
      exact and_congr_right (fun _ => by omega)
  · rw [ite_eq_right hi, mem_prefixCuts, mem_prefixCuts]
    change (j ∈ T ∧ j.val < i.val + 1) ↔ j ∈ T ∧ j.val < i.val
    by_cases hj : j ∈ T
    · have hv : j.val ≠ i.val := by
        intro h
        exact hi ((Fin.ext h) ▸ hj)
      simp only [hj, true_and]
      omega
    · simp only [hj, false_and]

theorem runWord_strict_iff (hnN : n ≤ N) (T : Finset (Fin (n - 1)))
    (i : Fin (n - 1)) : runWord hnN T (left i) < runWord hnN T (right i) ↔ i ∈ T := by
  classical
  change (prefixCuts T (left i)).card < (prefixCuts T (right i)).card ↔ i ∈ T
  rw [prefixCuts_right]
  have hnot : i ∉ prefixCuts T (left i) := by simp [mem_prefixCuts, left]
  by_cases hi : i ∈ T <;> simp [hi, Finset.card_insert_of_notMem hnot]

theorem isOrdinary_runWord_iff (hnN : n ≤ N) (S T : Finset (Fin (n - 1))) :
    IsOrdinary S (runWord hnN T) ↔ S ⊆ T := by
  constructor
  · intro h i hi
    exact (runWord_strict_iff hnN T i).mp (h.2 i hi)
  · intro h
    exact ⟨runWord_monotone hnN T, fun i hi => (runWord_strict_iff hnN T i).mpr (h hi)⟩

noncomputable def wordExponent (w : Fin n → Fin N) : Fin N →₀ ℕ :=
  ∑ i, Finsupp.single (w i) 1

theorem wordExponent_apply (w : Fin n → Fin N) (r : Fin N) :
    wordExponent w r = (Finset.univ.filter (fun i => w i = r)).card := by
  classical
  simp only [wordExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

noncomputable def runExponent (hnN : n ≤ N) (T : Finset (Fin (n - 1))) : Fin N →₀ ℕ :=
  wordExponent (runWord hnN T)

theorem eq_of_wordExponent_eq (f g : Fin n → Fin N) (hf : Monotone f) (hg : Monotone g)
    (h : wordExponent f = wordExponent g) : f = g := by
  apply MonotoneFiniteFibers.eq_of_fiber_cards f g hf hg
  intro r
  simpa only [wordExponent_apply] using congrArg (fun d : Fin N →₀ ℕ => d r) h

theorem prod_X_eq_monomial (R : Type*) [CommRing R] (w : Fin n → Fin N) :
    (∏ i, MvPolynomial.X (w i) : MvPolynomial (Fin N) R) =
      MvPolynomial.monomial (wordExponent w) 1 := by
  classical
  simpa only [wordExponent, Finset.prod_const_one, MvPolynomial.X] using
    (MvPolynomial.monomial_sum_prod Finset.univ (fun i => Finsupp.single (w i) 1)
      (fun _ => (1 : R))).symm

theorem coeff_fundamental_runExponent (R : Type*) [CommRing R] (hnN : n ≤ N)
    (S T : Finset (Fin (n - 1))) :
    (fundamental R n N S).coeff (runExponent hnN T) =
      if S ⊆ T then 1 else 0 := by
  classical
  unfold fundamental
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single (runWord hnN T)]
  · by_cases hs : S ⊆ T
    · simp [isOrdinary_runWord_iff, hs, prod_X_eq_monomial, runExponent]
    · simp [isOrdinary_runWord_iff, hs]
  · intro w _ hne
    by_cases hw : IsOrdinary S w
    · have hexp : wordExponent w ≠ runExponent hnN T := by
        intro h
        exact hne (eq_of_wordExponent_eq w _ hw.1 (runWord_monotone hnN T) h)
      simp [hw, prod_X_eq_monomial, hexp]
    · simp [hw]
  · simp

end LeanSF.FundamentalPolynomials

end

/-! ## FundamentalCoefficientMatrix -/

section

/-! A genuine finite coefficient matrix proves injectivity of signed fundamental realization. -/

@[expose] public section

namespace LeanSF.FundamentalPolynomials

open CoefficientField

abbrev Cuts (n : ℕ) := Finset (Fin (n - 1))

theorem map_fundamental {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A)
    (n N : ℕ) (S : Cuts n) :
    MvPolynomial.map f (fundamental R n N S) = fundamental A n N S := by
  classical
  simp only [fundamental, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp

theorem map_signedFundamental {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A)
    (rho : R) (n N : ℕ) (S : Cuts n) :
    MvPolynomial.map f (signedFundamental R rho n N S) =
      signedFundamental A (f rho) n N S := by
  classical
  let _ := SignedAlphabet.fintype (Fin N)
  simp only [signedFundamental, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs
  · rw [map_prod]
    apply Finset.prod_congr rfl
    intro i _
    unfold SignedAlphabet.weight
    split_ifs <;> simp
  · simp

noncomputable def ordinaryRealizeOver (R : Type*) [CommRing R] (n N : ℕ) :
    (Cuts n → R) →ₗ[R] MvPolynomial (Fin N) R := by
  classical
  exact
    { toFun := fun c => ∑ S, c S • fundamental R n N S
      map_add' := by intro c d; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro a c; simp [Pi.smul_apply, smul_smul, Finset.smul_sum] }

noncomputable def signedRealizeOver (R : Type*) [CommRing R] (rho : R) (n N : ℕ) :
    (Cuts n → R) →ₗ[R] MvPolynomial (Fin N) R := by
  classical
  exact
    { toFun := fun c => ∑ S, c S • signedFundamental R rho n N S
      map_add' := by intro c d; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro a c; simp [Pi.smul_apply, smul_smul, Finset.smul_sum] }

noncomputable def ordinaryRealize (N n : ℕ) :
    (Cuts n → RationalFunction) →ₗ[RationalFunction] MvPolynomial (Fin N) RationalFunction :=
  ordinaryRealizeOver RationalFunction n N

noncomputable def signedRealize (N n : ℕ) :
    (Cuts n → RationalFunction) →ₗ[RationalFunction] MvPolynomial (Fin N) RationalFunction :=
  signedRealizeOver RationalFunction q n N

@[simp] theorem ordinaryRealize_apply (N n : ℕ) (c : Cuts n → RationalFunction) :
    ordinaryRealize N n c = ∑ S, c S • fundamental RationalFunction n N S := rfl

@[simp] theorem signedRealize_apply (N n : ℕ) (c : Cuts n → RationalFunction) :
    signedRealize N n c = ∑ S, c S • signedFundamental RationalFunction q n N S := rfl

noncomputable def signedCoefficientMatrix {n N : ℕ} (hnN : n ≤ N) :
    Matrix (Cuts n) (Cuts n) ParameterPolynomial :=
  fun T S => (signedFundamental ParameterPolynomial (MvPolynomial.X 0) n N S).coeff
    (runExponent hnN T)

theorem signedCoefficientMatrix_origin {n N : ℕ} (hnN : n ≤ N) (T S : Cuts n) :
    (signedCoefficientMatrix hnN).map (MvPolynomial.eval (fun _ => (0 : ℚ))) T S =
      (-1 : ℚ) ^ n * (if Sᶜ ⊆ T then 1 else 0) := by
  classical
  change MvPolynomial.eval (fun _ => (0 : ℚ))
    ((signedFundamental ParameterPolynomial (MvPolynomial.X 0) n N S).coeff
      (runExponent hnN T)) = _
  rw [← MvPolynomial.coeff_map, map_signedFundamental]
  simp only [MvPolynomial.eval_X]
  rw [signedFundamental_zero]
  rw [show (-1 : MvPolynomial (Fin N) ℚ) ^ n = MvPolynomial.C ((-1 : ℚ) ^ n) by simp]
  rw [MvPolynomial.coeff_C_mul, coeff_fundamental_runExponent]

theorem signedCoefficientMatrix_origin_injective {n N : ℕ} (hnN : n ≤ N) :
    Function.Injective
      (((signedCoefficientMatrix hnN).map (MvPolynomial.eval (fun _ => (0 : ℚ)))).mulVec) := by
  classical
  let Z : Matrix (Cuts n) (Cuts n) ℚ := fun S T => if S ⊆ T then 1 else 0
  have hdet : Z.det = 1 := by
    apply SubsetUnitriangular.det_eq_one
    · intro S T h
      exact ite_eq_right h
    · intro S
      exact ite_eq_left (Finset.Subset.refl S)
  have hzinj : Function.Injective Z.transpose.mulVec := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [Matrix.det_transpose, hdet]
    exact isUnit_one
  have hscale (c : Cuts n → ℚ) (T : Cuts n) :
      (((signedCoefficientMatrix hnN).map (MvPolynomial.eval (fun _ => (0 : ℚ)))).mulVec c) T =
        (-1 : ℚ) ^ n * (Z.transpose.mulVec (fun S => c Sᶜ)) T := by
    simp only [Matrix.mulVec, dotProduct, signedCoefficientMatrix_origin, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    apply Fintype.sum_bijective (fun S : Cuts n => Sᶜ)
      (Function.Involutive.bijective (fun S : Cuts n => compl_compl S))
    intro S
    change (if Sᶜ ⊆ T then (1 : ℚ) else 0) * c S =
      (if Sᶜ ⊆ T then 1 else 0) * c Sᶜᶜ
    rw [compl_compl]
  intro c d h
  have hz : Z.transpose.mulVec (fun S => c Sᶜ) = Z.transpose.mulVec (fun S => d Sᶜ) := by
    funext T
    have hT := congrFun h T
    rw [hscale, hscale] at hT
    exact mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℚ) ≠ 0)) hT
  have hc := hzinj hz
  funext S
  simpa only [compl_compl] using congrFun hc Sᶜ

theorem signedCoefficientMatrix_injective {n N : ℕ} (hnN : n ≤ N) :
    Function.Injective
      (((signedCoefficientMatrix hnN).map
        (algebraMap ParameterPolynomial RationalFunction)).mulVec) :=
  ParameterMatrixSpecialization.mulVec_injective_of_origin_injective _
    (signedCoefficientMatrix_origin_injective hnN)

theorem signedCoefficientMatrix_map {n N : ℕ} (hnN : n ≤ N) (T S : Cuts n) :
    (signedCoefficientMatrix hnN).map (algebraMap ParameterPolynomial RationalFunction) T S =
      (signedFundamental RationalFunction q n N S).coeff (runExponent hnN T) := by
  change algebraMap ParameterPolynomial RationalFunction
    ((signedFundamental ParameterPolynomial (MvPolynomial.X 0) n N S).coeff
      (runExponent hnN T)) = _
  rw [← MvPolynomial.coeff_map, map_signedFundamental]
  rfl

theorem signedRealize_injective {n N : ℕ} (hnN : n ≤ N) :
    Function.Injective (signedRealize N n) := by
  classical
  intro c d h
  apply signedCoefficientMatrix_injective hnN
  funext T
  have hc := congrArg (fun p : MvPolynomial (Fin N) RationalFunction =>
    p.coeff (runExponent hnN T)) h
  simpa only [signedRealize_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    smul_eq_mul, Matrix.mulVec, dotProduct, signedCoefficientMatrix_map, mul_comm] using hc

end LeanSF.FundamentalPolynomials

end

