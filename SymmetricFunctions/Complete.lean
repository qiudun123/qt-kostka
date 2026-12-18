module

public import SymmetricFunctions.GradedSpecialization
public import SymmetricFunctions.Coefficients

/-!
# Integral complete symmetric functions

The complete functions `h_k` are defined over a commutative ring by the finite
recurrence expressing `E(-u) H(u) = 1`, with `h_0 = 1`.  No rational division
is used.  The ring hypothesis reflects subtraction in this implementation.
The convolution theorems expose the recurrence without unfolding recursion.

Finite-alphabet identification with mathlib's `MvPolynomial.hsymm` is proved
in `SymmetricFunctions.CompleteSpecialization`.
-/

@[expose] public section

namespace LeanSF.SymmetricFunction

/-- The finite pairs `(i,j)` with `i+j = k` and `i > 0`, used for the nonconstant part of the
elementary/complete inverse recurrence. -/
def completeTerms (k : ℕ) : Finset (ℕ × ℕ) :=
  {a ∈ Finset.antidiagonal k | 0 < a.1}

/-- Every recursive index `j` in `completeTerms k` is strictly below `k`, justifying the definition
of `h_k` by recursion. -/
theorem completeTerms_snd_lt (k : ℕ) (a : completeTerms k) : a.val.2 < k := by
  have ha := Finset.mem_filter.mp a.property
  have hs := Finset.mem_antidiagonal.mp ha.1
  omega

/-- The stable complete function `h_k`, defined integrally by `h_0 = 1` and the recurrence `h_k =
-∑_(i+j=k, i>0) (-1)^i e_i h_j` for positive `k`. -/
noncomputable def complete (R : Type*) [CommRing R] (k : ℕ) : SymmetricFunction R :=
  if k = 0 then 1 else
    -(∑ a : completeTerms k, (-1 : R) ^ a.val.1 • (elementary R a.val.1 * complete R a.val.2))
termination_by k
decreasing_by exact completeTerms_snd_lt _ a

/-- The complete function of degree zero is `h_0 = 1`. -/
@[simp] theorem complete_zero (R : Type*) [CommRing R] : complete R 0 = 1 := by
  rw [complete, ite_eq_left rfl]

/-- For positive `k`, express `h_k` by the finite elementary/complete inverse recurrence, with all
recursive indices smaller than `k`. -/
theorem complete_pos (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    complete R k =
      -(∑ a : completeTerms k, (-1 : R) ^ a.val.1 • (elementary R a.val.1 * complete R a.val.2)) := by
  rw [complete, ite_eq_right hk.ne']

/-- The complete function `h_k` is homogeneous of symmetric-function degree `k`. -/
theorem complete_isHomogeneous (R : Type*) [CommRing R] (k : ℕ) :
    IsHomogeneous (complete R k) k := by
  change MvPolynomial.IsWeightedHomogeneous Nat.succ (complete R k) k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      rw [complete_zero]
      exact MvPolynomial.isWeightedHomogeneous_one R Nat.succ
    · rw [complete_pos R (Nat.pos_of_ne_zero hk)]
      apply MvPolynomial.IsWeightedHomogeneous.neg
      apply MvPolynomial.IsWeightedHomogeneous.sum
      intro a _
      have ha := Finset.mem_filter.mp a.property
      have hs := Finset.mem_antidiagonal.mp ha.1
      have ht := (elementary_isHomogeneous R a.val.1).mul
        (ih a.val.2 (completeTerms_snd_lt k a))
      refine (MvPolynomial.mem_weightedHomogeneousSubmodule R Nat.succ k _).mp ?_
      apply (MvPolynomial.weightedHomogeneousSubmodule R Nat.succ k).smul_mem
      apply (MvPolynomial.mem_weightedHomogeneousSubmodule R Nat.succ k _).mpr
      simpa only [hs] using ht

/-- The coefficient of positive degree `k+1` in `E(-u) H(u)` vanishes: `∑_(i+j=k+1) (-1)^i e_i h_j =
0`. -/
theorem elementary_complete_convolution_succ (R : Type*) [CommRing R] (k : ℕ) :
    ∑ a ∈ Finset.antidiagonal (k + 1),
      (-1 : R) ^ a.1 • (elementary R a.1 * complete R a.2) = 0 := by
  let term := fun a : ℕ × ℕ => (-1 : R) ^ a.1 • (elementary R a.1 * complete R a.2)
  have hz : {a ∈ Finset.antidiagonal (k + 1) | ¬ 0 < a.1} = {(0, k + 1)} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton]
    constructor
    · intro h
      have h0 : a.1 = 0 := by omega
      apply Prod.ext <;> simp_all
    · rintro rfl
      simp
  change ∑ a ∈ Finset.antidiagonal (k + 1), term a = 0
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal (k + 1))
    (fun a => 0 < a.1), hz, Finset.sum_singleton]
  change (∑ a ∈ completeTerms (k + 1), term a) + term (0, k + 1) = 0
  simp only [term, pow_zero, elementary_zero, one_mul, one_smul]
  rw [complete_pos R (Nat.succ_pos k)]
  change (∑ a ∈ completeTerms (k + 1), term a) + -(∑ a : completeTerms (k + 1), term a.val) = 0
  rw [Finset.sum_coe_sort (s := completeTerms (k + 1)) (f := term)]
  exact add_neg_cancel _

/-- The coefficient form of `E(-u) H(u) = 1`, including the constant coefficient `1` at `k = 0`. -/
theorem elementary_complete_convolution (R : Type*) [CommRing R] (k : ℕ) :
    (∑ a ∈ Finset.antidiagonal k,
      (-1 : R) ^ a.1 • (elementary R a.1 * complete R a.2)) = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k => simpa using elementary_complete_convolution_succ R k

/-- Complete symmetric functions commute with a change of coefficient ring along a ring
homomorphism. -/
theorem mapCoefficients_complete {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (k : ℕ) : mapCoefficients φ (complete R k) = complete S k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      simp only [complete_zero, map_one]
    · rw [complete_pos R (Nat.pos_of_ne_zero hk), complete_pos S (Nat.pos_of_ne_zero hk)]
      simp only [map_neg, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro a _
      change MvPolynomial.map φ ((-1 : R) ^ a.val.1 • (elementary R a.val.1 * complete R a.val.2)) = _
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
        map_pow, map_neg, map_one]
      rw [show MvPolynomial.map φ (elementary R a.val.1) = elementary S a.val.1 from
        mapCoefficients_elementary φ a.val.1]
      rw [show MvPolynomial.map φ (complete R a.val.2) = complete S a.val.2 from
        ih a.val.2 (completeTerms_snd_lt k a)]

end LeanSF.SymmetricFunction
