module

public import SymmetricFunctions.FiniteKernelCoefficients
public import SymmetricFunctions.ExponentShapeProduct
public import SymmetricFunctions.CoefficientLinearExtension
public import SymmetricFunctions.PowerBasisCoefficients
public import SymmetricFunctions.SymmetricSeries

/-! Extracting a partition exponent from the actual elementary kernel gives exactly the finite monomial symmetric polynomial. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

open PowerSeriesFactor

noncomputable def finiteElementaryKernelCoefficient (R : Type*) [CommRing R] (σ : Type*) [Fintype σ]
    {n : ℕ} (μ : Nat.Partition n) : MvPolynomial σ R :=
  mvPolynomialLinearExtension (MvPolynomial.lcoeff R (partitionExponent μ))
    (PowerSeries.coeff n (finiteKernel (elementarySeries R) (Finset.univ : Finset σ)))

theorem finiteElementaryKernelCoefficient_eq_msymm (R : Type*) [CommRing R]
    (σ : Type*) [Fintype σ] [DecidableEq σ] {n : ℕ} (μ : Nat.Partition n) :
    finiteElementaryKernelCoefficient R σ μ = MvPolynomial.msymm σ R μ := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [finiteElementaryKernelCoefficient, coeff_mvPolynomialLinearExtension]
  change ((PowerSeries.coeff n (finiteKernel (elementarySeries R) (Finset.univ : Finset σ))).coeff d).coeff
    (partitionExponent μ) = _
  rw [finiteKernel_coeff_coeff]
  by_cases hd : d ∈ Finset.finsuppAntidiag (Finset.univ : Finset σ) n
  · rw [ite_eq_left hd]
    simp only [elementarySeries, PowerSeries.coeff_mk]
    have hn : d.degree = n := (Finset.mem_finsuppAntidiag'.mp hd).1
    rw [prod_elementary_eq_exponentShape R d hn Finset.univ (Finset.subset_univ _),
      elementaryProduct_eq_monomial, MvPolynomial.coeff_monomial]
    simp only [(partitionExponent_injective n).eq_iff]
    have hm := coeff_msymm_of_sym (R := R) (exponentSym d hn) μ
    rw [exponentSym_exponent] at hm
    exact hm.symm
  · rw [ite_eq_right hd]
    change (0 : R) = _
    have hn : d.degree ≠ n := by
      intro hn
      exact hd (Finset.mem_finsuppAntidiag'.mpr ⟨hn, Finset.subset_univ _⟩)
    exact ((msymm_isHomogeneous (R := R) μ).coeff_eq_zero hn).symm

end LeanSF.SymmetricFunction
