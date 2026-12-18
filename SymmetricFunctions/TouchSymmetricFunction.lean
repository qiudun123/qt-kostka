module

public import SymmetricFunctions.TouchGeneratingPolynomial
public import SymmetricFunctions.QPochhammerCoordinates
import all Mathlib.RingTheory.OreLocalization.Basic

/-! The actual E_(d,j) are the unique finite q-Pochhammer coordinates of e_d[X(1-z)/(1-q)]. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

@[expose] noncomputable def touchPolynomialBasis : Module.Basis ℕ Symmetric (Polynomial Symmetric) :=
  QPochhammer.basis RationalFunction Symmetric q (parameter_ne_zero 0)
    (fun n => one_sub_parameter_pow_ne_zero 0 n n.property)

@[expose] noncomputable def touchBasisPolynomial (j : ℕ) : Polynomial Symmetric :=
  Polynomial.map MvPolynomial.C (QPochhammer.polynomial RationalFunction q j)

@[simp] theorem touchPolynomialBasis_apply (j : ℕ) :
    touchPolynomialBasis j = touchBasisPolynomial j := by
  with_unfolding_all
    exact QPochhammer.basis_apply RationalFunction Symmetric q (parameter_ne_zero 0)
      (fun n => one_sub_parameter_pow_ne_zero 0 n n.property) j

@[simp] theorem touchBasisPolynomial_zero : touchBasisPolynomial 0 = 1 := by
  rw [touchBasisPolynomial, QPochhammer.polynomial_zero, Polynomial.map_one]

@[expose] noncomputable def touchE (d j : ℕ) : Symmetric :=
  touchPolynomialBasis.repr (touchGeneratingPolynomial d) j

theorem touchE_eq_zero_of_lt {d j : ℕ} (hdj : d < j) : touchE d j = 0 := by
  with_unfolding_all
    exact PolynomialSequence.repr_eq_zero_of_degree_lt
      (QPochhammer.sequence RationalFunction Symmetric q (parameter_ne_zero 0)
        (fun n => one_sub_parameter_pow_ne_zero 0 n n.property))
      (QPochhammer.sequence_leadingCoeff_isUnit RationalFunction Symmetric q (parameter_ne_zero 0)
        (fun n => one_sub_parameter_pow_ne_zero 0 n n.property))
      (touchGeneratingPolynomial d)
      (lt_of_le_of_lt Polynomial.degree_le_natDegree
        (by exact_mod_cast (touchGeneratingPolynomial_natDegree_le d).trans_lt hdj))

theorem touchGeneratingPolynomial_expansion (d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), touchE d j • touchBasisPolynomial j) =
      touchGeneratingPolynomial d := by
  with_unfolding_all
    exact PolynomialSequence.sum_repr_range
      (QPochhammer.sequence RationalFunction Symmetric q (parameter_ne_zero 0)
        (fun n => one_sub_parameter_pow_ne_zero 0 n n.property))
      (QPochhammer.sequence_leadingCoeff_isUnit RationalFunction Symmetric q (parameter_ne_zero 0)
        (fun n => one_sub_parameter_pow_ne_zero 0 n n.property))
      (touchGeneratingPolynomial d) d (touchGeneratingPolynomial_natDegree_le d)

theorem touchE_isHomogeneous (d j : ℕ) : IsHomogeneous (touchE d j) d := by
  with_unfolding_all
    have hP : polynomialLinearMap (homogeneousComponent RationalFunction d)
        (touchGeneratingPolynomial d) = touchGeneratingPolynomial d := by
      apply Polynomial.ext
      intro n
      rw [polynomialLinearMap_coeff]
      exact MvPolynomial.weightedHomogeneousComponent_eq_self
        (touchGeneratingPolynomial_coeff_isHomogeneous d n)
    have h := QPochhammer.basis_repr_polynomialLinearMap RationalFunction Symmetric q
      (parameter_ne_zero 0) (fun n => one_sub_parameter_pow_ne_zero 0 n n.property)
      (homogeneousComponent RationalFunction d) (touchGeneratingPolynomial d) j
    rw [hP] at h
    have heq : homogeneousComponent RationalFunction d (touchE d j) = touchE d j := h.symm
    rw [← heq]
    exact homogeneousComponent_isHomogeneous RationalFunction d _

@[simp] theorem touchBasisPolynomial_eval_q (j : ℕ) :
    (touchBasisPolynomial j).eval (MvPolynomial.C q) = 1 := by
  with_unfolding_all
    rw [touchBasisPolynomial, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      QPochhammer.polynomial_eval_q RationalFunction q
        (fun n => one_sub_parameter_pow_ne_zero 0 n n.property), map_one]

theorem touchBasisPolynomial_eval_one (j : ℕ) :
    (touchBasisPolynomial j).eval (1 : Symmetric) = if j = 0 then 1 else 0 := by
  with_unfolding_all
    by_cases hj : j = 0
    · subst j
      rw [touchBasisPolynomial_zero, Polynomial.eval_one, ite_eq_left rfl]
    · rw [ite_eq_right hj]
      change (Polynomial.map MvPolynomial.C (QPochhammer.polynomial RationalFunction q j)).eval
        (MvPolynomial.C 1) = 0
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply,
        QPochhammer.polynomial_eval_one RationalFunction q (Nat.pos_of_ne_zero hj), map_zero]

theorem touchE_zero_index {d : ℕ} (hd : 0 < d) : touchE d 0 = 0 := by
  with_unfolding_all
    have h := congrArg (fun P : Polynomial Symmetric => P.eval (1 : Symmetric))
      (touchGeneratingPolynomial_expansion d)
    rw [touchGeneratingPolynomial_eval_one hd] at h
    simpa only [Polynomial.eval_finsetSum, Algebra.smul_def, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval_mul, Polynomial.eval_C,
      touchBasisPolynomial_eval_one, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ite_true] using h

theorem touchGeneratingPolynomial_positive_expansion {d : ℕ} (hd : 0 < d) :
    (∑ j ∈ Finset.Icc 1 d, touchE d j • touchBasisPolynomial j) =
      touchGeneratingPolynomial d := by
  classical
  calc
    _ = ∑ j ∈ Finset.range (d + 1), touchE d j • touchBasisPolynomial j := by
      apply Finset.sum_subset
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_range.mpr (by omega)
      · intro j hj hn
        have hj0 : j = 0 := by
          rw [Finset.mem_range] at hj
          rw [Finset.mem_Icc] at hn
          omega
        rw [hj0, touchE_zero_index hd, zero_smul]
    _ = _ := touchGeneratingPolynomial_expansion d

theorem sum_touchE_range (d : ℕ) :
    (∑ j ∈ Finset.range (d + 1), touchE d j) = elementary RationalFunction d := by
  with_unfolding_all
    have h := congrArg (fun P : Polynomial Symmetric => P.eval (MvPolynomial.C q))
      (touchGeneratingPolynomial_expansion d)
    rw [touchGeneratingPolynomial_eval_q] at h
    simpa only [Polynomial.eval_finsetSum, Algebra.smul_def, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval_mul, Polynomial.eval_C,
      touchBasisPolynomial_eval_q, smul_eq_mul, mul_one] using h

theorem sum_touchE {d : ℕ} (hd : 0 < d) :
    (∑ j ∈ Finset.Icc 1 d, touchE d j) = elementary RationalFunction d := by
  with_unfolding_all
    have h := congrArg (fun P : Polynomial Symmetric => P.eval (MvPolynomial.C q))
      (touchGeneratingPolynomial_positive_expansion hd)
    rw [touchGeneratingPolynomial_eval_q] at h
    simpa only [Polynomial.eval_finsetSum, Algebra.smul_def, Polynomial.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Polynomial.eval_mul, Polynomial.eval_C,
      touchBasisPolynomial_eval_q, smul_eq_mul, mul_one] using h

theorem touchE_zero_degree (j : ℕ) : touchE 0 j = if j = 0 then 1 else 0 := by
  with_unfolding_all
    have hb : touchPolynomialBasis 0 = 1 := by
      rw [touchPolynomialBasis_apply, touchBasisPolynomial_zero]
    rw [touchE, touchGeneratingPolynomial_zero, ← hb, Module.Basis.repr_self]
    simp only [Finsupp.single_apply, eq_comm]

@[simp] theorem touchE_one_one : touchE 1 1 = elementary RationalFunction 1 := by
  with_unfolding_all
    simpa only [Finset.Icc_self, Finset.sum_singleton] using sum_touchE Nat.zero_lt_one

end LeanSF.CoefficientField
