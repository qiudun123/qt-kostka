module

public import SymmetricFunctions.WeightedPolynomialDegree

/-! Exact variable-difference degrees and coefficient-scaled factor bounds for arbitrary natural weights. -/

@[expose] public section

namespace LeanSF.PolynomialWeight

variable (R : Type*) {σ : Type*}

theorem weightedTotalDegree_C [CommSemiring R] (w : σ → ℕ) (r : R) :
    MvPolynomial.weightedTotalDegree w (MvPolynomial.C r) = 0 := by
  rw [← natDegree_weightedLift, weightedLift_C, Polynomial.natDegree_C]

theorem weightedTotalDegree_X [CommSemiring R] [Nontrivial R] (w : σ → ℕ) (j : σ) :
    MvPolynomial.weightedTotalDegree w (MvPolynomial.X j : MvPolynomial σ R) = w j := by
  rw [← natDegree_weightedLift, weightedLift_X, Polynomial.natDegree_monomial_eq _ (MvPolynomial.X_ne_zero j)]

theorem weightedTotalDegree_C_mul_le [CommSemiring R] (w : σ → ℕ) (r : R) (P : MvPolynomial σ R) :
    MvPolynomial.weightedTotalDegree w (MvPolynomial.C r * P) ≤ MvPolynomial.weightedTotalDegree w P := by
  simpa only [weightedTotalDegree_C, zero_add] using weightedTotalDegree_mul_le R w (MvPolynomial.C r) P

theorem weightedTotalDegree_neg [CommRing R] (w : σ → ℕ) (P : MvPolynomial σ R) :
    MvPolynomial.weightedTotalDegree w (-P) = MvPolynomial.weightedTotalDegree w P := by
  rw [← natDegree_weightedLift R w (-P), map_neg, Polynomial.natDegree_neg, natDegree_weightedLift]

theorem weightedTotalDegree_sub_le [CommRing R] (w : σ → ℕ) (P Q : MvPolynomial σ R) :
    MvPolynomial.weightedTotalDegree w (P - Q) ≤
      max (MvPolynomial.weightedTotalDegree w P) (MvPolynomial.weightedTotalDegree w Q) := by
  rw [sub_eq_add_neg]
  simpa only [weightedTotalDegree_neg] using weightedTotalDegree_add_le R w P (-Q)

theorem weightedTotalDegree_X_sub_C_mul_X_le [CommRing R] [Nontrivial R]
    (w : σ → ℕ) (i j : σ) (b : R) :
    MvPolynomial.weightedTotalDegree w (MvPolynomial.X i - MvPolynomial.C b * MvPolynomial.X j) ≤
      max (w i) (w j) := by
  apply (weightedTotalDegree_sub_le R w _ _).trans
  rw [weightedTotalDegree_X]
  exact max_le_max le_rfl ((weightedTotalDegree_C_mul_le R w b _).trans (weightedTotalDegree_X R w j).le)

theorem weightedTotalDegree_X_sub_X [CommRing R] [Nontrivial R]
    (w : σ → ℕ) {i j : σ} (hij : i ≠ j) :
    MvPolynomial.weightedTotalDegree w (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ R) =
      max (w i) (w j) := by
  classical
  apply le_antisymm
  · simpa only [weightedTotalDegree_X] using
      weightedTotalDegree_sub_le R w (MvPolynomial.X i) (MvPolynomial.X j)
  · have hi : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ R).coeff (Finsupp.single i 1) = 1 := by
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_X,
        Finsupp.single_left_inj one_ne_zero, ite_true, ite_eq_right (Ne.symm hij), sub_zero]
    have hj : (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ R).coeff (Finsupp.single j 1) = -1 := by
      simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_X,
        Finsupp.single_left_inj one_ne_zero, ite_true, ite_eq_right hij, zero_sub]
    apply max_le
    · have h := MvPolynomial.le_weightedTotalDegree w
        (MvPolynomial.mem_support_iff.mpr (hi.trans_ne one_ne_zero))
      simpa only [Finsupp.weight_single, one_smul] using h
    · have h := MvPolynomial.le_weightedTotalDegree w
        (MvPolynomial.mem_support_iff.mpr (hj.trans_ne (neg_ne_zero.mpr one_ne_zero)))
      simpa only [Finsupp.weight_single, one_smul] using h

end LeanSF.PolynomialWeight
