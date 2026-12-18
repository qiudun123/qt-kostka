module

public import SymmetricFunctions.ElementaryKernelMonomial

/-! The actual elementary kernel has its full finite Cauchy expansion, also after any linear coefficient functional. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

open PowerSeriesFactor

theorem finiteElementaryKernel_linear_expansion (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] (σ : Type*) [Fintype σ] [DecidableEq σ]
    (L : SymmetricFunction R →ₗ[R] A) (n : ℕ) :
    mvPolynomialLinearExtension L
        (PowerSeries.coeff n (finiteKernel (elementarySeries R) (Finset.univ : Finset σ))) =
      ∑ μ : Nat.Partition n, MvPolynomial.C (L (elementaryProduct R μ)) *
        MvPolynomial.map (algebraMap R A) (MvPolynomial.msymm σ R μ) := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [coeff_mvPolynomialLinearExtension, finiteKernel_coeff_coeff]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  by_cases hd : d ∈ Finset.finsuppAntidiag (Finset.univ : Finset σ) n
  · rw [ite_eq_left hd]
    simp only [elementarySeries, PowerSeries.coeff_mk]
    have hn : d.degree = n := (Finset.mem_finsuppAntidiag'.mp hd).1
    rw [prod_elementary_eq_exponentShape R d hn Finset.univ (Finset.subset_univ _)]
    have hm (μ : Nat.Partition n) := coeff_msymm_of_sym (R := R) (exponentSym d hn) μ
    simp only [exponentSym_exponent] at hm
    simp only [hm, apply_ite, map_one, map_zero, mul_one, mul_zero]
    simp
  · rw [ite_eq_right hd, map_zero]
    have hn : d.degree ≠ n := by
      intro hn
      exact hd (Finset.mem_finsuppAntidiag'.mpr ⟨hn, Finset.subset_univ _⟩)
    have hm (μ : Nat.Partition n) := (msymm_isHomogeneous (R := R) μ).coeff_eq_zero hn
    simp only [hm, map_zero, mul_zero, Finset.sum_const_zero]

theorem finiteElementaryKernel_expansion (R : Type*) [CommRing R]
    (σ : Type*) [Fintype σ] [DecidableEq σ] (n : ℕ) :
    PowerSeries.coeff n (finiteKernel (elementarySeries R) (Finset.univ : Finset σ)) =
      ∑ μ : Nat.Partition n, MvPolynomial.C (elementaryProduct R μ) *
        MvPolynomial.map (algebraMap R (SymmetricFunction R)) (MvPolynomial.msymm σ R μ) := by
  simpa only [mvPolynomialLinearExtension_id, LinearMap.id_apply] using
    finiteElementaryKernel_linear_expansion R (SymmetricFunction R) σ LinearMap.id n

end LeanSF.SymmetricFunction
