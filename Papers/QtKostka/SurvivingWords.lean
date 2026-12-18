module

public import Papers.QtKostka.SignChange

/-!
# Surviving words in a monomial coefficient

Only an unsigned filling of the specified content with a nonzero
sum over its sign choices can contribute. The chosen alphabet has
exactly n letters, enough for injectivity even for an empty diagram.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField FundamentalWords FundamentalPolynomials
open SignedAlphabet FundamentalShuffle FundamentalSymmetricCompatibility
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {A : Type}

/-- A nonzero coefficient on the signed alphabet has a surviving unsigned word. -/
theorem exists_surviving [Fintype A] [LinearOrder A] (i : Fin 2) (e : Fin k × Bool ≃ A)
    (μ : Nat.Partition n) (hk : n ≤ k) (α : Fin k → ℕ)
    (h : (readDifference k i (fillingFunction q t μ).val).coeff (alphabetExponent α) ≠ 0) :
    ∃ w : Fin n → Fin k, HasContent α w ∧ signingSum i e μ w ≠ 0 := by
  rw [difference_signingSum i e μ hk, MvPolynomial.coeff_sum] at h
  obtain ⟨w,_,hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_smul, smul_eq_mul, prod_X_eq_monomial, MvPolynomial.coeff_monomial] at hw
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hw
  refine ⟨w, (wordExponent_eq_iff w).mp ?_, ha⟩
  by_contra he
  exact hb (ite_eq_right he)

/-- A support bound on all surviving words gives the precise scaled Schur flag. -/
theorem filling_flag [Fintype A] [LinearOrder A] (i : Fin 2) (e : Fin n × Bool ≃ A)
    (μ lam : Nat.Partition n)
    (h : ∀ (ρ : Nat.Partition n) (w : Fin n → Fin n),
       HasContent (rowVector ρ) w → signingSum i e μ w ≠ 0 → partitionDominanceLE ρ lam.conjugate) :
    ∀ ν, (schurBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit i) n
        (fillingFunction q t μ)) ν ≠ 0 → partitionDominanceLE lam ν := by
  apply scaled_schur_support
  intro ρ hρ
  obtain ⟨w,hw,hs⟩ := exists_surviving i e μ le_rfl (rowVector ρ) hρ
  exact h ρ w hw hs

end LeanSF.QtKostka
