module

public import Papers.QtKostka.MarkLetter

/-!
# Power sums for each signed order

For every positive degree the alternating cut coefficients evaluate
on signed letters with the required factor. The computation depends
only on the signs and weights of the letters.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField FundamentalWords FundamentalPolynomials
open SignedAlphabet FundamentalShuffle FundamentalSymmetricCompatibility
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {A : Type} [Fintype A] [LinearOrder A]

/-- The contribution of the two signs on a single variable. -/
theorem two_sign_powers (i : Fin 2) (a : Fin k) (r : ℕ+) :
    (∑ b : Bool, (if !b then 1 else (-1 : MvPolynomial (Fin k) RationalFunction) ^
      ((r : ℕ)-1)) * (MvPolynomial.C (signFactor i b) * MvPolynomial.X a) ^ (r : ℕ)) =
      MvPolynomial.C (parameter i ^ (r : ℕ) - 1) * MvPolynomial.X a ^ (r : ℕ) := by
  have hs : (-1 : MvPolynomial (Fin k) RationalFunction) ^ ((r : ℕ)-1) * (-1) ^ (r : ℕ) = -1 := by
    have he : (-1 : MvPolynomial (Fin k) RationalFunction) ^ (r : ℕ) =
        (-1) ^ ((r : ℕ)-1) * (-1) := by
      rw [← pow_succ, show (r : ℕ)-1+1=(r : ℕ) from Nat.sub_add_cancel r.property]
    rw [he, ← mul_assoc, ← mul_pow]
    rw [show (-1 : MvPolynomial (Fin k) RationalFunction) * -1 = 1 by ring, one_pow, one_mul]
  simp only [Fintype.sum_bool, signFactor, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte, one_mul, map_neg, map_one, mul_pow,
    ← mul_assoc, hs, map_sub, map_pow]
  ring

/-- Evaluate the alternating sum on the full image of the chosen alphabet. -/
theorem marked_power_sum (i : Fin 2) (e : Fin k × Bool ≃ A) (r : ℕ+) :
    orderedRealize (markWeight i e) r (alternatingCoefficients RationalFunction r) =
      (parameter i ^ (r : ℕ) - 1) • MvPolynomial.psum (Fin k) RationalFunction (r : ℕ) := by
  let _ := SignedAlphabet.fintype A
  change (∑ S : Cuts r, (-1 : RationalFunction) ^ S.card •
    weightedFundamental (markWeight i e) r S) = _
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]
  rw [alternating_weightedFundamental (markWeight i e) r r.property]
  let g := fun x : Letter A =>
    (if (ofLex x).2 then 1 else (-1 : MvPolynomial (Fin k) RationalFunction) ^ ((r : ℕ)-1)) *
      markWeight i e x ^ (r : ℕ)
  have hh : (∑ x, g x) = ∑ a, g (markLetter e a) := by
    symm
    apply Fintype.sum_of_injective (markLetter e) (markLetter_injective e)
    · intro x hx
      simp only [g, markWeight_outside i e x hx, zero_pow (show (r : ℕ) ≠ 0 from r.property.ne'), mul_zero]
    · exact fun a => rfl
  rw [hh, Fintype.sum_prod_type, MvPolynomial.psum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [g, markWeight_apply]
  exact two_sign_powers i a r

end LeanSF.QtKostka
