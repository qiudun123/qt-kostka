module

public import SymmetricFunctions.PowerEvaluationInto
public import SymmetricFunctions.GradedCoordinates
public import Mathlib.Algebra.Polynomial.BigOperators

/-! Weighted homogeneous substitution controls the auxiliary polynomial degree and the degree of every actual symmetric-function coefficient. -/

@[expose] public section

namespace LeanSF

theorem polynomial_eval₂Hom_natDegree_le {R A σ : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {w : σ → ℕ} {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsWeightedHomogeneous w d) (g : σ → Polynomial A)
    (hg : ∀ i, (g i).natDegree ≤ w i) :
    (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap R A)) g f).natDegree ≤ d := by
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simp only [map_zero, Polynomial.natDegree_zero, Nat.zero_le]
  | add p q hp hq ihp ihq =>
    rw [map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le ihp ihq)
  | monomial s r hs =>
    rw [MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply]
    apply (Polynomial.natDegree_mul_le).trans
    rw [Polynomial.natDegree_C, zero_add, ← hs]
    apply (Polynomial.natDegree_prod_le s.support (fun i => g i ^ s i)).trans
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
    apply Finset.sum_le_sum
    intro i _
    exact (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left (s i) (hg i))

def PolynomialCoefficientsHomogeneous {R τ : Type*} [CommSemiring R]
    (v : τ → ℕ) (P : Polynomial (MvPolynomial τ R)) (d : ℕ) : Prop :=
  ∀ n, (P.coeff n).IsWeightedHomogeneous v d

theorem polynomialCoefficientsHomogeneous_C {R τ : Type*} [CommSemiring R]
    {v : τ → ℕ} {f : MvPolynomial τ R} {d : ℕ} (hf : f.IsWeightedHomogeneous v d) :
    PolynomialCoefficientsHomogeneous v (Polynomial.C f) d := by
  intro n
  rw [Polynomial.coeff_C]
  split_ifs
  · exact hf
  · exact MvPolynomial.isWeightedHomogeneous_zero R v d

theorem PolynomialCoefficientsHomogeneous.mul {R τ : Type*} [CommSemiring R]
    {v : τ → ℕ} {P Q : Polynomial (MvPolynomial τ R)} {d e : ℕ}
    (hP : PolynomialCoefficientsHomogeneous v P d) (hQ : PolynomialCoefficientsHomogeneous v Q e) :
    PolynomialCoefficientsHomogeneous v (P * Q) (d + e) := by
  intro n
  rw [Polynomial.coeff_mul]
  exact MvPolynomial.IsWeightedHomogeneous.sum _ _ _ (fun a _ => (hP a.1).mul (hQ a.2))

theorem PolynomialCoefficientsHomogeneous.pow {R τ : Type*} [CommSemiring R]
    {v : τ → ℕ} {P : Polynomial (MvPolynomial τ R)} {d : ℕ}
    (hP : PolynomialCoefficientsHomogeneous v P d) (k : ℕ) :
    PolynomialCoefficientsHomogeneous v (P ^ k) (k * d) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.zero_mul, ← Polynomial.C_1]
    exact polynomialCoefficientsHomogeneous_C (MvPolynomial.isWeightedHomogeneous_one R v)
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hP

theorem PolynomialCoefficientsHomogeneous.prod {R τ ι : Type*} [CommSemiring R]
    {v : τ → ℕ} (s : Finset ι) (P : ι → Polynomial (MvPolynomial τ R)) (d : ι → ℕ)
    (h : ∀ i ∈ s, PolynomialCoefficientsHomogeneous v (P i) (d i)) :
    PolynomialCoefficientsHomogeneous v (∏ i ∈ s, P i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← Polynomial.C_1]
    exact polynomialCoefficientsHomogeneous_C (MvPolynomial.isWeightedHomogeneous_one R v)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem polynomial_eval₂Hom_coefficientsHomogeneous {R σ τ : Type*} [CommSemiring R]
    {w : σ → ℕ} {v : τ → ℕ} {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsWeightedHomogeneous w d) (g : σ → Polynomial (MvPolynomial τ R))
    (hg : ∀ i, PolynomialCoefficientsHomogeneous v (g i) (w i)) :
    PolynomialCoefficientsHomogeneous v
      (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) g f) d := by
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
    intro n
    rw [map_zero, Polynomial.coeff_zero]
    exact MvPolynomial.isWeightedHomogeneous_zero R v d
  | add p q hp hq ihp ihq =>
    intro n
    rw [map_add, Polynomial.coeff_add]
    exact (ihp n).add (ihq n)
  | monomial s r hs =>
    rw [MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply]
    have hprod := PolynomialCoefficientsHomogeneous.prod s.support (fun i => g i ^ s i)
      (fun i => s i * w i) (fun i _ => (hg i).pow (s i))
    have hC := polynomialCoefficientsHomogeneous_C (MvPolynomial.isWeightedHomogeneous_C v r)
    have hsum : (∑ i ∈ s.support, s i * w i) = d := by
      simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hs
    simpa only [Finsupp.prod, hsum, zero_add]
      using hC.mul hprod

namespace SymmetricFunction

noncomputable def polynomialPowerScale (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Polynomial R) : SymmetricFunction R →ₐ[R] Polynomial (SymmetricFunction R) :=
  powerEvaluationInto R (Polynomial (SymmetricFunction R))
    (fun n => Polynomial.map MvPolynomial.C (a n) * Polynomial.C (powerSum R n))

@[simp] theorem polynomialPowerScale_powerSum (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Polynomial R) (n : ℕ+) :
    polynomialPowerScale R a (powerSum R n) =
      Polynomial.map MvPolynomial.C (a n) * Polynomial.C (powerSum R n) :=
  powerEvaluationInto_powerSum R _ _ n

theorem polynomialPowerScale_coeff_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Polynomial R) {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) (j : ℕ) :
    IsHomogeneous ((polynomialPowerScale R a f).coeff j) d := by
  apply polynomial_eval₂Hom_coefficientsHomogeneous (positivePowerSumAlgEquiv_symm_isHomogeneous R hf)
  intro n j
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_map]
  exact (powerSum_isHomogeneous R n).C_mul ((a n).coeff j)

theorem polynomialPowerScale_natDegree_le (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Polynomial R) (ha : ∀ n : ℕ+, (a n).natDegree ≤ (n : ℕ))
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) :
    (polynomialPowerScale R a f).natDegree ≤ d := by
  apply polynomial_eval₂Hom_natDegree_le (positivePowerSumAlgEquiv_symm_isHomogeneous R hf)
  intro n
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, add_zero]
  exact Polynomial.natDegree_map_le.trans (ha n)

theorem polynomialPowerScale_eval (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Polynomial R) (z : R) (f : SymmetricFunction R) :
    (polynomialPowerScale R a f).eval (MvPolynomial.C z) =
      powerScale R (fun n => (a n).eval z) f := by
  let ev : Polynomial (SymmetricFunction R) →ₐ[R] SymmetricFunction R :=
    (Polynomial.aeval (MvPolynomial.C z)).restrictScalars R
  have h : ev.comp (polynomialPowerScale R a) = powerScale R (fun n => (a n).eval z) := by
    apply power_algHom_ext
    intro n
    rw [AlgHom.comp_apply, polynomialPowerScale_powerSum]
    change (Polynomial.map MvPolynomial.C (a n) * Polynomial.C (powerSum R n)).eval
      (MvPolynomial.C z) = _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, powerScale_powerSum]
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun h f

end SymmetricFunction
end LeanSF
