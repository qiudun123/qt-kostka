module

public import SymmetricFunctions.DyckPolynomialLowering
public import SymmetricFunctions.FiniteVirtualAlphabet

/-! Remaining marked factors survive actual lowering, for the general marked descent. -/

@[expose] public section

namespace LeanSF.CoefficientField.DyckPolynomial

open SymmetricFunction FiniteKernel

theorem lower_X_castSucc_mul {j : ℕ} (i : Fin j) (F : Level (j + 1)) :
    lower j (MvPolynomial.X i.castSucc * F) = MvPolynomial.X i * lower j F := by
  classical
  have hm {n : ℕ} (k : Fin n) (d : Fin n →₀ ℕ) (f : Symmetric) :
      MvPolynomial.X k * MvPolynomial.monomial d f =
        MvPolynomial.monomial (Finsupp.single k 1 + d) f := by
    change MvPolynomial.monomial (Finsupp.single k 1) 1 * MvPolynomial.monomial d f = _
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
  induction F using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [mul_add, map_add, hP, hQ]
  | monomial d f =>
    rw [hm, lower_monomial, lower_monomial, hm]
    have he : initialExponent (Finsupp.single i.castSucc 1 + d) =
        Finsupp.single i 1 + initialExponent d := by
      ext k
      simp [initialExponent_apply, Finsupp.single_apply]
    have hl : (Finsupp.single i.castSucc 1 + d : Fin (j + 1) →₀ ℕ) (Fin.last j) =
        d (Fin.last j) := by
      have hi := ne_of_lt (Fin.castSucc_lt_last i)
      simp [hi]
    rw [he, hl]

theorem lower_initial_product_mul {j : ℕ} (S : Finset (Fin j)) (F : Level (j + 1)) :
    lower j ((∏ i ∈ S, MvPolynomial.X i.castSucc) * F) =
      (∏ i ∈ S, MvPolynomial.X i) * lower j F := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_mul]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_assoc,
      lower_X_castSucc_mul, ih, mul_assoc]

theorem lower_marked_product (j : ℕ) (F : Level (j + 1)) :
    lower j ((∏ i : Fin (j + 1), MvPolynomial.X i) * F) =
      (∏ i : Fin j, MvPolynomial.X i) * lower j (MvPolynomial.X (Fin.last j) * F) := by
  rw [Fin.prod_univ_castSucc, mul_assoc, lower_initial_product_mul]

variable {A ι : Type*} [Field A] [Algebra RationalFunction A]

theorem evaluate_marked_product (j : ℕ) (s : Finset ι) (u : ι → A) (y : Fin j → A)
    (F : Level j) :
    evaluate j s u y ((∏ i : Fin j, MvPolynomial.X i) * F) =
      (∏ i : Fin j, y i) * evaluate j s u y F := by
  have hm : evaluate j s u y ((∏ i : Fin j, MvPolynomial.X i) * F) =
      evaluate j s u y (∏ i : Fin j, MvPolynomial.X i) * evaluate j s u y F :=
    map_mul (evaluate j s u y) _ _
  have hp : evaluate j s u y (∏ i : Fin j, MvPolynomial.X i) =
      ∏ i : Fin j, evaluate j s u y (MvPolynomial.X i) := map_prod _ _ _
  rw [hm, hp]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact MvPolynomial.eval₂_X _ _ i

theorem evaluate_lower_marked_product [Algebra ℚ A] [DecidableEq ι]
    (j : ℕ) (s : Finset ι) (u : ι → A) (hu : Set.InjOn u s)
    (h0 : ∀ i ∈ s, u i ≠ 0) (y : Fin j → A) (F : Level (j + 1)) :
    evaluate j s u y (lower j ((∏ i : Fin (j + 1), MvPolynomial.X i) * F)) =
      (∏ k : Fin j, y k) * ((1 - algebraMap RationalFunction A q) *
        ∑ i ∈ s, differenceWeight s u (algebraMap RationalFunction A q) i * u i *
          evaluate (j + 1) (s.erase i) u (Fin.snoc y (u i)) F) := by
  have hdiv : MvPolynomial.X (Fin.last j) ∣ (∏ i : Fin (j + 1), MvPolynomial.X i) * F := by
    refine ⟨(∏ i : Fin j, MvPolynomial.X i.castSucc) * F, ?_⟩
    rw [Fin.prod_univ_castSucc]
    ring
  rw [evaluate_lower_of_last_dvd s u hu h0 y _ hdiv]
  simp_rw [evaluate_marked_product]
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end LeanSF.CoefficientField.DyckPolynomial
