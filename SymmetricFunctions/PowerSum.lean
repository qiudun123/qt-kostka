module

public import SymmetricFunctions.GradedSpecialization
public import SymmetricFunctions.Stability
public import SymmetricFunctions.Coefficients
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Stable positive power sums

Newton's integral recurrence constructs `p_k = ∑ x_i^k` for positive `k`
inside the elementary-coordinate algebra.  The public `powerSum` uses `ℕ+`.
The auxiliary value at zero is `0`, not the finite polynomial `p_0`.

In `n` letters, `p_0 = n`; this depends on alphabet size, so over a nontrivial
ring no single stable function has all the finite `p_0` specializations.
The positive functions are homogeneous and natural under coefficient maps.
-/

@[expose] public section

namespace LeanSF.SymmetricFunction

/-- The pairs `(i,j)` with `i+j = k` and `0 < i < k`, indexing the lower-degree terms in Newton's
recurrence for `p_k`. -/
def powerSumTerms (k : ℕ) : Finset (ℕ × ℕ) :=
  {a ∈ Finset.antidiagonal k | a.1 ∈ Set.Ioo 0 k}

/-- The power-sum index `j` in a Newton recurrence term is less than `k`. -/
theorem powerSumTerms_snd_lt (k : ℕ) (a : powerSumTerms k) : a.val.2 < k := by
  have ha := Finset.mem_filter.mp a.property
  have hs := Finset.mem_antidiagonal.mp ha.1
  have hp := ha.2.1
  omega

/-- The power-sum index `j` in a Newton recurrence term is positive, so its finite specialization is
the usual positive power sum. -/
theorem powerSumTerms_snd_pos (k : ℕ) (a : powerSumTerms k) : 0 < a.val.2 := by
  have ha := Finset.mem_filter.mp a.property
  have hs := Finset.mem_antidiagonal.mp ha.1
  have hp := ha.2.2
  omega

/-- The integral Newton recurrence in elementary coordinates, with auxiliary value `0` at index
zero. Only its positive values model stable power sums. -/
noncomputable def powerSumAux (R : Type*) [CommRing R] (k : ℕ) : SymmetricFunction R :=
  if k = 0 then 0 else
    (-1) ^ (k + 1) * k * elementary R k -
      ∑ a : powerSumTerms k, (-1) ^ a.val.1 * elementary R a.val.1 * powerSumAux R a.val.2
termination_by k
decreasing_by exact powerSumTerms_snd_lt _ a

/-- For positive `k`, expand `p_k` as `(-1)^(k+1) k e_k - ∑_(i+j=k,0<i<k) (-1)^i e_i p_j`. -/
theorem powerSumAux_pos (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    powerSumAux R k = (-1) ^ (k + 1) * k * elementary R k -
      ∑ a : powerSumTerms k, (-1) ^ a.val.1 * elementary R a.val.1 * powerSumAux R a.val.2 := by
  rw [powerSumAux, ite_eq_right hk.ne']

/-- The stable positive power sum `p_k`. The index is a positive natural because finite `p_0` varies
with alphabet size. -/
noncomputable def powerSum (R : Type*) [CommRing R] (k : ℕ+) : SymmetricFunction R :=
  powerSumAux R k

/-- At a positive index, the auxiliary Newton recurrence specializes to `∑ x_i^k` in every finite
alphabet. -/
theorem specialize_powerSumAux (R : Type*) [CommRing R] (n k : ℕ) (hk : 0 < k) :
    (specialize R n (powerSumAux R k)).val = MvPolynomial.psum (Fin n) R k := by
  revert hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    rw [specialize_coe, powerSumAux_pos R hk]
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum]
    simp only [← specialize_coe, specialize_elementary, FiniteSymmetricPolynomial.coe_elementary]
    rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) R k hk]
    congr 1
    change (∑ a : powerSumTerms k, _) = ∑ a ∈ powerSumTerms k, _
    conv_rhs => rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih a.val.2 (powerSumTerms_snd_lt k a) (powerSumTerms_snd_pos k a)]

/-- The finite specialization of stable `p_k` is mathlib's `MvPolynomial.psum` for the same positive
index. -/
theorem specialize_powerSum (R : Type*) [CommRing R] (n : ℕ) (k : ℕ+) :
    (specialize R n (powerSum R k)).val = MvPolynomial.psum (Fin n) R k :=
  specialize_powerSumAux R n k k.property

/-- The auxiliary Newton polynomial at index `k` is homogeneous of degree `k`; at zero this is the
zero polynomial. -/
theorem powerSumAux_isHomogeneous (R : Type*) [CommRing R] (k : ℕ) :
    IsHomogeneous (powerSumAux R k) k := by
  change MvPolynomial.IsWeightedHomogeneous Nat.succ (powerSumAux R k) k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have hz : powerSumAux R 0 = 0 := by rw [powerSumAux, ite_eq_left rfl]
      rw [hz]
      exact MvPolynomial.isWeightedHomogeneous_zero R Nat.succ 0
    · rw [powerSumAux_pos R (Nat.pos_of_ne_zero hk)]
      apply MvPolynomial.IsWeightedHomogeneous.sub
      · simpa only [map_mul, map_pow, map_neg, map_one, map_natCast] using
          MvPolynomial.IsWeightedHomogeneous.C_mul (elementary_isHomogeneous R k)
            (((-1 : R) ^ (k + 1)) * k)
      · apply MvPolynomial.IsWeightedHomogeneous.sum
        intro a _
        have ha := Finset.mem_filter.mp a.property
        have hs := Finset.mem_antidiagonal.mp ha.1
        have hc : ((-1 : SymmetricFunction R) ^ a.val.1).IsWeightedHomogeneous Nat.succ 0 := by
          simpa only [map_pow, map_neg, map_one] using
            MvPolynomial.isWeightedHomogeneous_C Nat.succ ((-1 : R) ^ a.val.1)
        have ht := (hc.mul (elementary_isHomogeneous R a.val.1)).mul
          (ih a.val.2 (powerSumTerms_snd_lt k a))
        simpa only [zero_add, hs] using ht

/-- The stable positive power sum `p_k` has symmetric-function degree `k`. -/
theorem powerSum_isHomogeneous (R : Type*) [CommRing R] (k : ℕ+) :
    IsHomogeneous (powerSum R k) k := powerSumAux_isHomogeneous R k

/-- The degree-one power sum is the first elementary function: `p_1 = e_1`. -/
theorem powerSum_one (R : Type*) [CommRing R] : powerSum R 1 = elementary R 1 := by
  apply (eq_iff_specialize R _ _).mpr
  intro n
  apply Subtype.ext
  simp only [specialize_powerSum, specialize_elementary, FiniteSymmetricPolynomial.coe_elementary,
    MvPolynomial.psum_one, MvPolynomial.esymm_one, PNat.val_ofNat]

/-- Positive power sums commute with coefficient-ring homomorphisms. -/
theorem mapCoefficients_powerSum {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (k : ℕ+) : mapCoefficients φ (powerSum R k) = powerSum S k := by
  apply (eq_iff_specialize S _ _).mpr
  intro n
  apply Subtype.ext
  rw [specialize_mapCoefficients, specialize_powerSum, specialize_powerSum]
  simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.map_X]

/-- Over a nontrivial commutative ring, no stable function specializes to finite `p_0` in every
alphabet; the empty and one-letter alphabets already contradict such a choice. -/
theorem no_stable_powerSum_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ ∃ f : SymmetricFunction R, ∀ n,
      (specialize R n f).val = MvPolynomial.psum (Fin n) R 0 := by
  rintro ⟨f, h⟩
  have h0 : specialize R 0 f = 0 := by
    apply Subtype.ext
    simpa using h 0
  have h1 : specialize R 1 f = 1 := by
    apply Subtype.ext
    simpa using h 1
  have hr := restrict_specialize R 0 f
  rw [h1, map_one, h0] at hr
  exact one_ne_zero hr

end LeanSF.SymmetricFunction
