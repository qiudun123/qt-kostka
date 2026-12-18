module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## WeightedHomogenization -/

section

/-! Actual one-variable weight tracking retains the original monomials as coefficients, so no same-weight cancellation loses information. -/

@[expose] public section

namespace LeanSF.PolynomialWeight

theorem polynomial_prod_monomial {A ι : Type*} [CommSemiring A]
    (s : Finset ι) (n : ι → ℕ) (a : ι → A) :
    (∏ j ∈ s, Polynomial.monomial (n j) (a j)) =
      Polynomial.monomial (∑ j ∈ s, n j) (∏ j ∈ s, a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj, ih,
      Polynomial.monomial_mul_monomial]

variable (R : Type*) [CommSemiring R] {σ : Type*}

noncomputable def weightedLift (w : σ → ℕ) :
    MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun j => Polynomial.monomial (w j) (MvPolynomial.X j))

@[simp] theorem weightedLift_C (w : σ → ℕ) (r : R) :
    weightedLift R w (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) :=
  MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem weightedLift_X (w : σ → ℕ) (j : σ) :
    weightedLift R w (MvPolynomial.X j) = Polynomial.monomial (w j) (MvPolynomial.X j) :=
  MvPolynomial.eval₂_X _ _ _

theorem weightedLift_monomial (w : σ → ℕ) (d : σ →₀ ℕ) (r : R) :
    weightedLift R w (MvPolynomial.monomial d r) =
      Polynomial.monomial (Finsupp.weight w d) (MvPolynomial.monomial d r) := by
  classical
  rw [weightedLift, MvPolynomial.eval₂Hom_monomial]
  change Polynomial.C (MvPolynomial.C r) *
    (∏ j ∈ d.support, Polynomial.monomial (w j) (MvPolynomial.X j) ^ d j) = _
  simp only [Polynomial.monomial_pow]
  rw [polynomial_prod_monomial, Polynomial.C_mul_monomial]
  have hw : (∑ j ∈ d.support, w j * d j) = Finsupp.weight w d := by
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm]
  rw [hw]
  congr 1
  exact MvPolynomial.monomial_eq.symm

theorem coeff_weightedLift (w : σ → ℕ) (P : MvPolynomial σ R) (n : ℕ) :
    (weightedLift R w P).coeff n = MvPolynomial.weightedHomogeneousComponent w n P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ]
  | monomial d r =>
    rw [weightedLift_monomial, Polynomial.coeff_monomial,
      MvPolynomial.weightedHomogeneousComponent_of_mem
        (MvPolynomial.isWeightedHomogeneous_monomial w d r rfl)]
    simp only [eq_comm]

theorem eval_one_weightedLift (w : σ → ℕ) (P : MvPolynomial σ R) :
    (weightedLift R w P).eval 1 = P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, Polynomial.eval_add, hP, hQ]
  | monomial d r => rw [weightedLift_monomial, Polynomial.eval_monomial, one_pow, mul_one]

theorem weightedLift_injective (w : σ → ℕ) : Function.Injective (weightedLift R w) := by
  intro P Q h
  simpa only [eval_one_weightedLift] using congrArg (Polynomial.eval 1) h

end LeanSF.PolynomialWeight

end

/-! ## WeightedPolynomialDegree -/

section

/-! Actual natural-number weighted degrees multiply over domains; weighted bounds can therefore be cancelled through a nonzero factor. -/

@[expose] public section

namespace LeanSF.PolynomialWeight

variable (R : Type*) [CommSemiring R] {σ : Type*}

theorem weightedLift_eq_zero_iff (w : σ → ℕ) (P : MvPolynomial σ R) :
    weightedLift R w P = 0 ↔ P = 0 := by
  constructor
  · intro h
    apply weightedLift_injective R w
    simpa only [map_zero] using h
  · rintro rfl
    exact map_zero _

theorem natDegree_weightedLift (w : σ → ℕ) (P : MvPolynomial σ R) :
    (weightedLift R w P).natDegree = MvPolynomial.weightedTotalDegree w P := by
  classical
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_weightedLift]
    exact MvPolynomial.weightedHomogeneousComponent_eq_zero n P hn
  · by_cases hp : P = 0
    · subst P
      simp only [map_zero, MvPolynomial.weightedTotalDegree_zero, bot_eq_zero, Polynomial.natDegree_zero, le_refl]
    · obtain ⟨d, hd⟩ := MvPolynomial.exists_coeff_ne_zero hp
      have hs : P.support.Nonempty := ⟨d, MvPolynomial.mem_support_iff.mpr hd⟩
      obtain ⟨e, he, hw⟩ := Finset.exists_mem_eq_sup P.support hs (fun d => Finsupp.weight w d)
      have hn : (weightedLift R w P).coeff (MvPolynomial.weightedTotalDegree w P) ≠ 0 := by
        rw [coeff_weightedLift]
        intro hz
        have hc := congrArg (fun Q : MvPolynomial σ R => Q.coeff e) hz
        rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hc
        have hw' : Finsupp.weight w e = MvPolynomial.weightedTotalDegree w P := hw.symm
        rw [ite_eq_left hw'] at hc
        exact (MvPolynomial.mem_support_iff.mp he) hc
      exact Polynomial.le_natDegree_of_ne_zero hn

theorem weightedTotalDegree_add_le (w : σ → ℕ) (P Q : MvPolynomial σ R) :
    MvPolynomial.weightedTotalDegree w (P + Q) ≤
      max (MvPolynomial.weightedTotalDegree w P) (MvPolynomial.weightedTotalDegree w Q) := by
  rw [← natDegree_weightedLift R w (P + Q), map_add,
    ← natDegree_weightedLift R w P, ← natDegree_weightedLift R w Q]
  exact Polynomial.natDegree_add_le _ _

theorem weightedTotalDegree_mul_le (w : σ → ℕ) (P Q : MvPolynomial σ R) :
    MvPolynomial.weightedTotalDegree w (P * Q) ≤
      MvPolynomial.weightedTotalDegree w P + MvPolynomial.weightedTotalDegree w Q := by
  rw [← natDegree_weightedLift R w (P * Q), map_mul,
    ← natDegree_weightedLift R w P, ← natDegree_weightedLift R w Q]
  exact Polynomial.natDegree_mul_le

theorem weightedTotalDegree_one (w : σ → ℕ) :
    MvPolynomial.weightedTotalDegree w (1 : MvPolynomial σ R) = 0 := by
  rw [← natDegree_weightedLift, map_one, Polynomial.natDegree_one]

theorem weightedTotalDegree_prod_le {ι : Type*} (w : σ → ℕ) (s : Finset ι)
    (P : ι → MvPolynomial σ R) :
    MvPolynomial.weightedTotalDegree w (∏ j ∈ s, P j) ≤
      ∑ j ∈ s, MvPolynomial.weightedTotalDegree w (P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty, weightedTotalDegree_one, le_refl]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (weightedTotalDegree_mul_le R w _ _).trans (Nat.add_le_add_left ih _)

theorem weightedTotalDegree_sum_le {ι : Type*} (w : σ → ℕ) (s : Finset ι)
    (P : ι → MvPolynomial σ R) (n : ℕ)
    (h : ∀ j ∈ s, MvPolynomial.weightedTotalDegree w (P j) ≤ n) :
    MvPolynomial.weightedTotalDegree w (∑ j ∈ s, P j) ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, MvPolynomial.weightedTotalDegree_zero, bot_eq_zero, Nat.zero_le]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    apply (weightedTotalDegree_add_le R w _ _).trans
    exact max_le (h j (Finset.mem_insert_self _ _))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

variable [NoZeroDivisors R]

theorem weightedTotalDegree_mul (w : σ → ℕ) {P Q : MvPolynomial σ R}
    (hp : P ≠ 0) (hq : Q ≠ 0) :
    MvPolynomial.weightedTotalDegree w (P * Q) =
      MvPolynomial.weightedTotalDegree w P + MvPolynomial.weightedTotalDegree w Q := by
  rw [← natDegree_weightedLift R w (P * Q), map_mul,
    Polynomial.natDegree_mul (mt (weightedLift_eq_zero_iff R w P).mp hp)
      (mt (weightedLift_eq_zero_iff R w Q).mp hq),
    natDegree_weightedLift, natDegree_weightedLift]

theorem weightedTotalDegree_prod {ι : Type*} [Nontrivial R] (w : σ → ℕ) (s : Finset ι)
    (P : ι → MvPolynomial σ R) (h : ∀ j ∈ s, P j ≠ 0) :
    MvPolynomial.weightedTotalDegree w (∏ j ∈ s, P j) =
      ∑ j ∈ s, MvPolynomial.weightedTotalDegree w (P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, weightedTotalDegree_one]
  | @insert j s hj ih =>
    have hs : ∀ k ∈ s, P k ≠ 0 := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      weightedTotalDegree_mul R w (h j (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr hs), ih hs]

theorem weightedTotalDegree'_mul (w : σ → ℕ) (P Q : MvPolynomial σ R) :
    MvPolynomial.weightedTotalDegree' w (P * Q) =
      MvPolynomial.weightedTotalDegree' w P + MvPolynomial.weightedTotalDegree' w Q := by
  by_cases hp : P = 0
  · simp only [hp, zero_mul, MvPolynomial.weightedTotalDegree'_zero, WithBot.bot_add]
  by_cases hq : Q = 0
  · simp only [hq, mul_zero, MvPolynomial.weightedTotalDegree'_zero, WithBot.add_bot]
  rw [MvPolynomial.weightedTotalDegree_coe w (P * Q) (mul_ne_zero hp hq),
    MvPolynomial.weightedTotalDegree_coe w P hp, MvPolynomial.weightedTotalDegree_coe w Q hq]
  exact_mod_cast weightedTotalDegree_mul R w hp hq

theorem weightedTotalDegree_le_of_mul (w : σ → ℕ) {P Q : MvPolynomial σ R}
    (hq : Q ≠ 0) {n : ℕ}
    (h : MvPolynomial.weightedTotalDegree w (P * Q) ≤ MvPolynomial.weightedTotalDegree w Q + n) :
    MvPolynomial.weightedTotalDegree w P ≤ n := by
  by_cases hp : P = 0
  · simp only [hp, MvPolynomial.weightedTotalDegree_zero, bot_eq_zero, Nat.zero_le]
  rw [weightedTotalDegree_mul R w hp hq] at h
  omega

end LeanSF.PolynomialWeight

end

