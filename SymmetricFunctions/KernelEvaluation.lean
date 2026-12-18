module

public import SymmetricFunctions.ElementaryKernelMonomial
public import SymmetricFunctions.KernelLinearEmbedding
public import SymmetricFunctions.ScalarGeneratingKernel

/-! Actual evaluation of kernel variables commutes with elementary coefficient extraction and recovers scalar monomial symmetric polynomials. -/

@[expose] public section

namespace LeanSF.FiniteKernel

open SymmetricFunction PowerSeriesFactor

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] {σ : Type*}

noncomputable def kernelEvaluation (u : σ → S) :
    MvPolynomial σ (SymmetricFunction R) →+* SymmetricFunction S :=
  MvPolynomial.eval₂Hom (coefficientBaseChange R S).toRingHom (fun j => MvPolynomial.C (u j))

@[simp] theorem kernelEvaluation_C (u : σ → S) (f : SymmetricFunction R) :
    kernelEvaluation R S u (MvPolynomial.C f) = coefficientBaseChange R S f :=
  MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem kernelEvaluation_X (u : σ → S) (j : σ) :
    kernelEvaluation R S u (MvPolynomial.X j) = MvPolynomial.C (u j) :=
  MvPolynomial.eval₂_X _ _ _

theorem kernelEvaluation_monomial (u : σ → S) (d : σ →₀ ℕ) (f : SymmetricFunction R) :
    kernelEvaluation R S u (MvPolynomial.monomial d f) =
      d.prod (fun j n => u j ^ n) • coefficientBaseChange R S f := by
  classical
  rw [kernelEvaluation, MvPolynomial.eval₂Hom_monomial]
  have hp : d.prod (fun j n => MvPolynomial.C (u j) ^ n) =
      (MvPolynomial.C (d.prod (fun j n => u j ^ n)) : SymmetricFunction S) := by
    simp only [Finsupp.prod, map_prod, map_pow]
  rw [hp, mul_comm, MvPolynomial.C_mul']
  rfl

theorem kernelEvaluation_coeff (u : σ → S) (P : MvPolynomial σ (SymmetricFunction R))
    (d : ℕ →₀ ℕ) :
    (kernelEvaluation R S u P).coeff d =
      MvPolynomial.aeval u (mvPolynomialLinearExtension (MvPolynomial.lcoeff R d) P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP, hQ]
  | monomial e f =>
    rw [kernelEvaluation_monomial, MvPolynomial.coeff_smul,
      mvPolynomialLinearExtension_monomial, MvPolynomial.aeval_monomial]
    change e.prod (fun j n => u j ^ n) *
      (MvPolynomial.map (algebraMap R S) f).coeff d = _
    rw [MvPolynomial.coeff_map]
    exact mul_comm _ _

theorem kernelEvaluation_elementaryKernel (u : σ → S) (s : Finset σ) :
    PowerSeries.map (kernelEvaluation R S u) (finiteKernel (elementarySeries R) s) =
      scalarKernel (elementarySeries S) s (fun j => MvPolynomial.C (u j)) := by
  simp only [finiteKernel, scalarKernel, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, elementarySeries,
    PowerSeries.coeff_mk, map_mul, map_pow, kernelEvaluation_X, kernelEvaluation_C,
    coefficientBaseChange_elementary]

theorem scalarElementaryKernel_partitionCoefficient [Fintype σ] [DecidableEq σ]
    (u : σ → S) {n : ℕ} (μ : Nat.Partition n) :
    (PowerSeries.coeff n (scalarKernel (elementarySeries S)
      (Finset.univ : Finset σ) (fun j => MvPolynomial.C (u j)))).coeff (partitionExponent μ) =
        MvPolynomial.aeval u (MvPolynomial.msymm σ R μ) := by
  rw [← kernelEvaluation_elementaryKernel R S u, PowerSeries.coeff_map, kernelEvaluation_coeff]
  change MvPolynomial.aeval u (finiteElementaryKernelCoefficient R σ μ) = _
  rw [finiteElementaryKernelCoefficient_eq_msymm]

theorem kernelCoefficientEmbedding_eq_kernelEvaluation (K : Type*) [Field K]
    (u : MvPolynomial σ (SymmetricFunction K)) :
    kernelCoefficientEmbedding K σ u =
      kernelEvaluation K (FractionRing (MvPolynomial σ K)) (independentNode K) u := by
  induction u using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial d f => rw [kernelCoefficientEmbedding_monomial, kernelEvaluation_monomial]

theorem kernelCoefficientEmbedding_coeff (K : Type*) [Field K]
    (P : MvPolynomial σ (SymmetricFunction K)) (d : ℕ →₀ ℕ) :
    (kernelCoefficientEmbedding K σ P).coeff d =
      MvPolynomial.aeval (independentNode K)
        (mvPolynomialLinearExtension (MvPolynomial.lcoeff K d) P) := by
  rw [kernelCoefficientEmbedding_eq_kernelEvaluation, kernelEvaluation_coeff]

end LeanSF.FiniteKernel
