module

public import SymmetricFunctions.Complete

/-! Scaling actual polynomial generators according to their symmetric-function weights. -/

@[expose] public section

namespace LeanSF

theorem aeval_weighted_scale {R σ : Type*} [CommSemiring R] {w : σ → ℕ}
    {f : MvPolynomial σ R} {d : ℕ} (hf : f.IsWeightedHomogeneous w d) (r : R) :
    MvPolynomial.aeval (fun i => MvPolynomial.C (r ^ w i) * MvPolynomial.X i) f =
      MvPolynomial.C (r ^ d) * f := by
  classical
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | add p q hp hq ihp ihq => simp only [map_add, ihp, ihq, mul_add]
  | monomial s a hs =>
    have hprod : (s.prod fun i k => (MvPolynomial.C (r ^ w i) * MvPolynomial.X i) ^ k) =
        MvPolynomial.C (r ^ d) * (s.prod fun i k => (MvPolynomial.X i : MvPolynomial σ R) ^ k) := by
      simp only [Finsupp.prod, mul_pow, ← map_pow (MvPolynomial.C : R →+* MvPolynomial σ R)]
      rw [Finset.prod_mul_distrib, ← map_prod (MvPolynomial.C : R →+* MvPolynomial σ R)]
      simp only [← pow_mul]
      have hw : (∑ i ∈ s.support, w i * s i) = d := by
        simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm] using hs
      rw [Finset.prod_pow_eq_pow_sum, hw]
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, hprod, MvPolynomial.monomial_eq]
    ring

namespace SymmetricFunction

noncomputable def degreeSign (R : Type*) [CommRing R] : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  MvPolynomial.aeval (fun i => MvPolynomial.C ((-1 : R) ^ (i + 1)) * MvPolynomial.X i)

theorem degreeSign_of_isHomogeneous (R : Type*) [CommRing R]
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) :
    degreeSign R f = (-1 : R) ^ d • f := by
  change MvPolynomial.aeval _ f = _
  rw [aeval_weighted_scale hf]
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]

theorem degreeSign_elementary (R : Type*) [CommRing R] (n : ℕ) :
    degreeSign R (elementary R n) = (-1 : R) ^ n • elementary R n :=
  degreeSign_of_isHomogeneous R (elementary_isHomogeneous R n)

theorem degreeSign_complete (R : Type*) [CommRing R] (n : ℕ) :
    degreeSign R (complete R n) = (-1 : R) ^ n • complete R n :=
  degreeSign_of_isHomogeneous R (complete_isHomogeneous R n)

theorem degreeSign_comp_self (R : Type*) [CommRing R] :
    (degreeSign R).comp (degreeSign R) = AlgHom.id R (SymmetricFunction R) := by
  ext i : 1
  change degreeSign R (degreeSign R (elementary R (i + 1))) = elementary R (i + 1)
  rw [degreeSign_elementary, map_smul, degreeSign_elementary, smul_smul]
  have h : (-1 : R) ^ (i + 1) * (-1) ^ (i + 1) = 1 := by
    rw [← mul_pow]
    simp only [neg_mul_neg, one_mul, one_pow]
  rw [h, one_smul]

end SymmetricFunction
end LeanSF
