module

public import Papers.QtKostka.WordBasis
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Divisibility and homogeneity for the neighboring interchange

A common divisor of two products whose first factors are relatively prime
divides the common second factor. To control the grading we compare the
top homogeneous component of the quotient after multiplication by the
nonzero diagonal.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

/-- Cancel relatively prime multipliers by decomposing the divisor. This does
not require a Bézout identity for the two multipliers. -/
theorem dvd_of_two_multiples {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    {d a b z : R} (hd : d ≠ 0) (hp : IsRelPrime a b)
    (ha : d ∣ a * z) (hb : d ∣ b * z) : d ∣ z := by
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ha
  obtain ⟨u, rfl⟩ := hy
  have hy0 : y ≠ 0 := fun e => hd (by rw [e, mul_zero])
  have hu : x ∣ b * u := by
    obtain ⟨r, hr⟩ := hb
    refine ⟨r, mul_left_cancel₀ hy0 ?_⟩
    calc
      y * (b * u) = b * (y * u) := mul_left_comm _ _ _
      _ = x * y * r := hr
      _ = y * (x * r) := by rw [mul_comm x y, mul_assoc]
  obtain ⟨r, hr⟩ := (hp.of_dvd_left hx).dvd_of_dvd_mul_left hu
  exact ⟨r, by rw [hr, mul_comm x y, mul_assoc]⟩

variable {n e d : ℕ} {K : Type*} [Field K] {p q : MvPolynomial (Fin n) K}

/-- Multiplication by a homogeneous polynomial shifts homogeneous components. -/
theorem component_mul_homogeneous (p : MvPolynomial (Fin n) K) (d : ℕ)
    (hq : q.IsHomogeneous e) :
    homogeneousComponent (d+e) (p * q) = homogeneousComponent d p * q := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have h : (monomial a c).IsHomogeneous a.degree := isHomogeneous_monomial c rfl
    rw [homogeneousComponent_of_mem (h.mul hq), homogeneousComponent_of_mem h]
    simp only [Nat.add_right_cancel_iff]
    split <;> simp
  | add p r hp hr => rw [add_mul, map_add, hp, hr, map_add, add_mul]

/-- In a nonzero product of the prescribed degree the quotient is homogeneous,
and the two actual degrees add up to the target degree. -/
theorem homogeneous_quotient (hp : p ≠ 0) (hq : q ≠ 0) (h : q.IsHomogeneous e)
    (hm : (p * q).IsHomogeneous d) :
    p.IsHomogeneous p.totalDegree ∧ p.totalDegree + e = d := by
  have hd := hm.totalDegree (mul_ne_zero hp hq)
  rw [totalDegree_mul_of_isDomain hp hq, h.totalDegree hq] at hd
  have he := component_mul_homogeneous p p.totalDegree h
  rw [hd, homogeneousComponent_eq_self hm] at he
  have h' : homogeneousComponent p.totalDegree p = p := (mul_right_cancel₀ hq he).symm
  refine ⟨?_, hd⟩
  have hph := homogeneousComponent_isHomogeneous p.totalDegree p
  rwa [h'] at hph

/-- A fixed multiplier that takes one nonzero diagonal value to degree d
takes every value of the same homogeneous degree to degree d, including zero. -/
theorem homogeneous_multiplier (hq : q ≠ 0) (h : q.IsHomogeneous e)
    (hm : (p * q).IsHomogeneous d) {r : MvPolynomial (Fin n) K} (hr : r.IsHomogeneous e) :
    (p * r).IsHomogeneous d := by
  by_cases hp : p = 0
  · rw [hp, zero_mul]
    exact isHomogeneous_zero _ _ _
  obtain ⟨hph, he⟩ := homogeneous_quotient hp hq h hm
  exact he ▸ hph.mul hr

end LeanSF.QtKostka
