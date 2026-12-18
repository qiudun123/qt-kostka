module

public import Papers.QtKostka.WordRoots
public import Papers.QtKostka.WordDivision

/-!
# Updating the next-letter polynomial and testing prime powers

Expand the root replacement by the divided difference at the root.
Record the prime power step for the coprime test, without any
requirement that the two polynomials generate the unit ideal.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Polynomial

variable {n : ℕ} {lam : Nat.Partition n} {K : Type*} [Field K]

/-- The second expression for the polynomial after replacing one root. -/
theorem letterPolynomial_update (t : K) (γ : Fin n → ℕ) (i : Fin n) :
    let x := nextValue t γ i
    let P := letterPolynomial t γ
    letterPolynomial t (appendContent γ i) =
      P + C ((1 - MvPolynomial.C t) * x) * ((P - C (P.eval x)) /ₘ (X - C x)) := by
  dsimp only
  rw [letterPolynomial_append,letterPolynomial_eval,map_zero,sub_zero,map_mul,map_mul,map_sub,map_one]
  have h : (X - C (nextValue t γ i)) *
      (letterPolynomial t γ /ₘ (X - C (nextValue t γ i))) = letterPolynomial t γ :=
    mul_divByMonic_eq_iff_isRoot.mpr (letterPolynomial_eval t γ i)
  linear_combination h

/-- The old roots are exactly the allowed next-letter values. -/
theorem letterPolynomial_roots_iff (t : K) (γ : Fin n → ℕ) (x : MvPolynomial (Fin n) K) :
    (letterPolynomial t γ).eval x = 0 ↔ ∃ i, x = nextValue t γ i := by
  simp [letterPolynomial, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

/-- For two relatively prime differences one multiplier avoids the prime.
Every indicated prime power dividing the diagonal divides the target entry. -/
theorem prime_power_test {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]
    {d a b z p : R} (hd : d ≠ 0) (hp : IsRelPrime a b)
    (ha : d ∣ a * z) (hb : d ∣ b * z) (h : Prime p) {e : ℕ} (he : p^e ∣ d) :
    (¬ p ∣ a ∨ ¬ p ∣ b) ∧ p^e ∣ z := by
  refine ⟨?_,he.trans (dvd_of_two_multiples hd hp ha hb)⟩
  by_cases hpa : p ∣ a
  · exact Or.inr (fun hpb => h.not_isUnit (hp hpa hpb))
  · exact Or.inl hpa


end LeanSF.QtKostka
