module

public import SymmetricFunctions.CompleteAlternant
public import Mathlib.Order.Preorder.Finite

/-! Exact coefficients of power alternants at strictly decreasing exponent vectors. -/

@[expose] public section

namespace LeanSF

noncomputable def alphabetExponent {N : ℕ} (r : Fin N → ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm r

@[simp] theorem alphabetExponent_apply {N : ℕ} (r : Fin N → ℕ) (i : Fin N) :
    alphabetExponent r i = r i := rfl

theorem alphabetExponent_injective {N : ℕ} :
    Function.Injective (@alphabetExponent N) := Finsupp.equivFunOnFinite.symm.injective

theorem prod_X_pow_eq_alphabetMonomial {N : ℕ} (R : Type*) [CommSemiring R]
    (r : Fin N → ℕ) :
    (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ r i) =
      MvPolynomial.monomial (alphabetExponent r) 1 := by
  classical
  rw [MvPolynomial.prod_X_pow]
  have he : Finsupp.indicator Finset.univ (fun i _ => r i) = alphabetExponent r := by
    apply Finsupp.ext
    intro i
    simp only [Finsupp.indicator_apply, Finset.mem_univ, dite_true, alphabetExponent_apply]
  rw [he]

theorem strictAnti_perm_eq {N : ℕ} (r s : Fin N → ℕ)
    (hr : StrictAnti r) (hs : StrictAnti s) (σ : Equiv.Perm (Fin N))
    (h : (fun i => r (σ i)) = s) : σ = 1 ∧ s = r := by
  have hm : StrictMono σ := by
    intro i j hij
    by_contra hn
    have hji : σ j ≤ σ i := le_of_not_gt hn
    have hle := hr.antitone hji
    have hi := congrFun h i
    have hj := congrFun h j
    rw [hi, hj] at hle
    exact (not_le_of_gt (hs hij)) hle
  have hσ : σ = 1 := Equiv.ext (fun i => congrFun hm.eq_id i)
  refine ⟨hσ, ?_⟩
  simpa only [hσ, Equiv.Perm.one_apply] using h.symm

namespace AlphabetSeries

theorem powerAlternant_det_eq_sum (R : Type*) [CommRing R]
    {N : ℕ} (r : Fin N → ℕ) :
    (powerAlternantMatrix (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R) r).det =
      ∑ σ : Equiv.Perm (Fin N), (((Equiv.Perm.sign σ : ℤ) : R) •
        MvPolynomial.monomial (alphabetExponent (fun i => r (σ i))) 1) := by
  classical
  rw [Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  simp only [powerAlternantMatrix, ← prod_X_pow_eq_alphabetMonomial]
  change (((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin N) R) * _) = _
  rw [Algebra.smul_def]
  congr 1

theorem coeff_powerAlternant_strictAnti (R : Type*) [CommRing R]
    {N : ℕ} (r s : Fin N → ℕ) (hr : StrictAnti r) (hs : StrictAnti s) :
    ((powerAlternantMatrix (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R) r).det).coeff
      (alphabetExponent s) = if s = r then 1 else 0 := by
  classical
  rw [powerAlternant_det_eq_sum]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
    smul_eq_mul]
  have he (σ : Equiv.Perm (Fin N)) :
      alphabetExponent (fun i => r (σ i)) = alphabetExponent s ↔ σ = 1 ∧ s = r := by
    constructor
    · intro h
      exact strictAnti_perm_eq r s hr hs σ (alphabetExponent_injective h)
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [he]
  by_cases hsr : s = r
  · simp [hsr]
  · simp [hsr]

end AlphabetSeries
end LeanSF
