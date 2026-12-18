module

public import Papers.QtKostka.AppendCrossing
public import Papers.QtKostka.ColorBasis
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.GroupWithZero.Associated

/-!
# The two linear forms of the append lemma

A coordinate outside the appended letters separates the first difference
from every polynomial multiple of the second one. Both differences have
total degree one, so they have no common nonunit divisor.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n : ℕ} {K : Type*} [Field K]

/-- The difference of the two content sums. -/
noncomputable def prefixDifference (t : K) (γ δ : Fin n → ℕ) : MvPolynomial (Fin n) K :=
  ∑ a, C (t ^ δ a - t ^ γ a) * X a

/-- The difference of the two newly appended values. -/
noncomputable def appendDifference (t : K) (γ δ : Fin n → ℕ) (i j : Fin n) :
    MvPolynomial (Fin n) K :=
  C (t ^ δ j) * X j - C (t ^ γ i) * X i

/-- Reading the coefficient of an individual variable by evaluation on its axis. -/
theorem eval_prefixDifference (t : K) (γ δ : Fin n → ℕ) (k : Fin n) :
    eval (Pi.single k 1) (prefixDifference t γ δ) = t ^ δ k - t ^ γ k := by
  simp only [prefixDifference, map_sum, map_mul, eval_C, eval_X]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]

/-- The last-coordinate difference evaluates to zero away from its two indices. -/
theorem eval_appendDifference_outside (t : K) (γ δ : Fin n → ℕ) {i j k : Fin n}
    (hi : k ≠ i) (hj : k ≠ j) :
    eval (Pi.single k 1) (appendDifference t γ δ i j) = 0 := by
  simp [appendDifference, Pi.single_eq_of_ne hi.symm, Pi.single_eq_of_ne hj.symm]

/-- A total degree bound of one is attained if a polynomial has different values
at the origin and at a specified point. -/
theorem totalDegree_one_of_eval {p : MvPolynomial (Fin n) K} {z : Fin n → K}
    (hd : p.totalDegree ≤ 1) (h0 : eval 0 p = 0) (hz : eval z p ≠ 0) : p.totalDegree = 1 := by
  by_contra h
  have hc := totalDegree_eq_zero_iff_eq_C.mp (by omega : p.totalDegree = 0)
  rw [hc, eval_C] at h0 hz
  exact hz h0

/-- A nonzero degree-zero polynomial over the field is a unit. -/
theorem constant_isUnit {p : MvPolynomial (Fin n) K} (hp : p ≠ 0)
    (hd : p.totalDegree = 0) : IsUnit p := by
  have he := totalDegree_eq_zero_iff_eq_C.mp hd
  have hc : p.coeff 0 ≠ 0 := by
    intro hz
    exact hp (he.trans (by rw [hz, map_zero]))
  exact he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map C

/-- Linear polynomials of total degree one are irreducible over a field. -/
theorem irreducible_linear {p : MvPolynomial (Fin n) K} (hd : p.totalDegree = 1) :
    Irreducible p := by
  have hp : p ≠ 0 := by
    intro he
    simp [he] at hd
  constructor
  · intro hu
    obtain ⟨q, hq⟩ := isUnit_iff_dvd_one.mp hu
    have hne : q ≠ 0 := fun e => one_ne_zero (hq.trans (by rw [e, mul_zero]))
    have hdeg := congrArg totalDegree hq
    rw [totalDegree_one, totalDegree_mul_of_isDomain hp hne, hd] at hdeg
    omega
  · intro a b h
    have ha : a ≠ 0 := fun e => hp (h.trans (by rw [e, zero_mul]))
    have hb : b ≠ 0 := fun e => hp (h.trans (by rw [e, mul_zero]))
    rw [h, totalDegree_mul_of_isDomain ha hb] at hd
    by_cases h0 : a.totalDegree = 0
    · exact .inl (constant_isUnit ha h0)
    · exact .inr (constant_isUnit hb (by omega))

/-- Degree one for the prefix difference when one coefficient is nonzero. -/
theorem prefixDifference_degree {t : K} {γ δ : Fin n → ℕ} {k : Fin n}
    (hk : t ^ δ k ≠ t ^ γ k) : (prefixDifference t γ δ).totalDegree = 1 := by
  apply totalDegree_one_of_eval (z := Pi.single k 1)
  · apply totalDegree_finsetSum_le
    intro a _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  · simp [prefixDifference]
  · rw [eval_prefixDifference]
    exact sub_ne_zero.mpr hk

/-- Degree one for the last-coordinate difference, allowing coincident letters. -/
theorem appendDifference_degree {t : K} {γ δ : Fin n → ℕ} {i j : Fin n} (ht : t ≠ 0)
    (hij : i = j → t ^ δ i ≠ t ^ γ i) :
    (appendDifference t γ δ i j).totalDegree = 1 := by
  apply totalDegree_one_of_eval (z := Pi.single i 1)
  · unfold appendDifference
    apply (totalDegree_sub _ _).trans
    apply max_le <;> apply (totalDegree_mul _ _).trans <;> rw [totalDegree_C, totalDegree_X]
  · simp [appendDifference]
  · by_cases he : i = j
    · subst j
      simpa [appendDifference] using sub_ne_zero.mpr (hij rfl)
    · simp [appendDifference, Pi.single_eq_of_ne (Ne.symm he), ht]

/-- The first form cannot be a multiple of the second if an outside coordinate differs. -/
theorem appendDifference_not_dvd {t : K} {γ δ : Fin n → ℕ} {i j k : Fin n}
    (hi : k ≠ i) (hj : k ≠ j) (hk : t ^ δ k ≠ t ^ γ k) :
    ¬ appendDifference t γ δ i j ∣ prefixDifference t γ δ := by
  rintro ⟨q, hq⟩
  have he := congrArg (eval (Pi.single k 1)) hq
  rw [eval_prefixDifference, map_mul, eval_appendDifference_outside _ _ _ hi hj, zero_mul] at he
  exact hk (sub_eq_zero.mp he)

/-- Exponents of any multiplicity in a word shorter than n are below the color modulus. -/
theorem content_exponent_lt {γ : Fin n → ℕ} (hb : ∑ a, γ a < n) (i : Fin n) :
    γ i < colorModulus n := by
  have h : γ i ≤ ∑ a, γ a := Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have := twice_lt_colorModulus n
  omega

/-- The two differences are nonzero, neither is a scalar multiple of the other,
and their only common divisors are units. -/
def IndependentLinearForms (p q : MvPolynomial (Fin n) K) : Prop :=
  p ≠ 0 ∧ q ≠ 0 ∧ (∀ c : K, p ≠ C c * q) ∧ (∀ c : K, q ≠ C c * p) ∧
    Irreducible p ∧ Irreducible q ∧ IsRelPrime p q

/-- Lemma A.3 with the polynomial ring over the actual color field. -/
def AppendLemma : Prop :=
  ∀ (n : ℕ) (μ : Nat.Partition n) (y : Fin n → ℤ) (γ δ : Fin n → ℕ) (i j : Fin n),
    (∑ k, γ k) = ∑ k, δ k → (∑ k, γ k) < n →
    ContentBefore (width μ) y γ δ →
    ContentBefore (width μ) y (appendContent δ j) (appendContent γ i) →
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    IndependentLinearForms (prefixDifference (tau n) γ δ) (appendDifference (tau n) γ δ i j)

/-- Reversal after appending forces coprimality in the polynomial ring. -/
theorem appendLemma : AppendLemma := by
  intro n μ y γ δ i j hs hb h hr
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have hL := width_pos μ (by omega)
  have hb' : (∑ a, δ a) < n := hs ▸ hb
  have diff (k : Fin n) (hne : γ k ≠ δ k) : tau n ^ δ k ≠ tau n ^ γ k :=
    fun e => hne ((tau_isPrimitiveRoot n).pow_inj (content_exponent_lt hb' k)
      (content_exponent_lt hb k) e).symm
  obtain ⟨k, hi, hj, hk⟩ := append_outside_difference hL hs h hr
  have hp := irreducible_linear (prefixDifference_degree (diff k hk))
  have ht : tau n ≠ 0 := (tau_isPrimitiveRoot n).ne_zero (Nat.ne_zero_of_lt (twice_lt_colorModulus n))
  have he (e : i = j) : tau n ^ δ i ≠ tau n ^ γ i := by
    subst j
    exact diff i (append_same_ne hL h hr)
  have hq := irreducible_linear (appendDifference_degree ht he)
  have hnd := appendDifference_not_dvd hi hj (diff k hk)
  have hrel := (hq.isRelPrime_iff_not_dvd.mpr hnd).symm
  refine ⟨hp.ne_zero, hq.ne_zero, ?_, ?_, hp, hq, hrel⟩
  · intro c e
    exact hnd ⟨C c, e.trans (mul_comm _ _)⟩
  · intro c e
    exact (hp.isRelPrime_iff_not_dvd.mp hrel) ⟨C c, e.trans (mul_comm _ _)⟩

end LeanSF.QtKostka
