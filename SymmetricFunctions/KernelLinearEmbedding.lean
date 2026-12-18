module

public import SymmetricFunctions.CoefficientBaseChange
public import SymmetricFunctions.IndependentKernelNodes
public import SymmetricFunctions.PowerSeriesFiniteKernel
public import SymmetricFunctions.SymmetricSeries
public import Mathlib.Algebra.MvPolynomial.Equiv
public import SymmetricFunctions.CoefficientLinearExtension

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## KernelCoefficientEmbedding -/

section

/-! Swapping actual kernel variables and symmetric generators, followed by a faithful fraction-field coefficient embedding. -/

@[expose] public section

namespace LeanSF.FiniteKernel

open SymmetricFunction

variable (K : Type*) [Field K] (ι : Type*)

noncomputable def kernelCoefficientEmbedding :
    MvPolynomial ι (SymmetricFunction K) →ₐ[K] SymmetricFunction (FractionRing (MvPolynomial ι K)) :=
  (MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom K (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))).comp
    (MvPolynomial.commAlgEquiv K ι ℕ).toAlgHom

theorem kernelCoefficientEmbedding_injective : Function.Injective (kernelCoefficientEmbedding K ι) := by
  intro f g h
  apply (MvPolynomial.commAlgEquiv K ι ℕ).injective
  apply MvPolynomial.map_injective (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))
    (IsFractionRing.injective _ _)
  exact h

@[simp] theorem kernelCoefficientEmbedding_C (f : SymmetricFunction K) :
    kernelCoefficientEmbedding K ι (MvPolynomial.C f) =
      coefficientBaseChange K (FractionRing (MvPolynomial ι K)) f := by
  change MvPolynomial.map (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))
    (MvPolynomial.commAlgEquiv K ι ℕ (MvPolynomial.C f)) = _
  rw [MvPolynomial.commAlgEquiv_C, MvPolynomial.map_map]
  change MvPolynomial.map ((algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))).comp
    (algebraMap K (MvPolynomial ι K))) f = _
  rw [← IsScalarTower.algebraMap_eq]
  rfl

@[simp] theorem kernelCoefficientEmbedding_X (j : ι) :
    kernelCoefficientEmbedding K ι (MvPolynomial.X j) = MvPolynomial.C (independentNode K j) := by
  change MvPolynomial.map (algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K)))
    (MvPolynomial.commAlgEquiv K ι ℕ (MvPolynomial.X j)) = _
  rw [MvPolynomial.commAlgEquiv_X, MvPolynomial.map_C]
  rfl

@[simp] theorem kernelCoefficientEmbedding_elementary (n : ℕ) :
    kernelCoefficientEmbedding K ι (MvPolynomial.C (elementary K n)) =
      elementary (FractionRing (MvPolynomial ι K)) n := by
  rw [kernelCoefficientEmbedding_C, coefficientBaseChange_elementary]

theorem kernelCoefficientEmbedding_finiteKernel (s : Finset ι) :
    PowerSeries.map (kernelCoefficientEmbedding K ι).toRingHom
        (PowerSeriesFactor.finiteKernel (elementarySeries K) s) =
      ∏ j ∈ s, PowerSeries.rescale (MvPolynomial.C (independentNode K j))
        (elementarySeries (FractionRing (MvPolynomial ι K))) := by
  simp only [PowerSeriesFactor.finiteKernel, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, elementarySeries, PowerSeries.coeff_mk,
    map_mul, map_pow]
  change kernelCoefficientEmbedding K ι (MvPolynomial.X j) ^ n *
    kernelCoefficientEmbedding K ι (MvPolynomial.C (elementary K n)) = _
  rw [kernelCoefficientEmbedding_X, kernelCoefficientEmbedding_elementary]

end LeanSF.FiniteKernel

end

/-! ## KernelLinearEmbedding -/

section

/-! The concrete faithful kernel embedding intertwines coefficientwise linear maps and their genuine scalar extensions. -/

@[expose] public section

namespace LeanSF.FiniteKernel

open SymmetricFunction

variable (K : Type*) [Field K] (ι : Type*)

theorem kernelCoefficientEmbedding_monomial (d : ι →₀ ℕ) (f : SymmetricFunction K) :
    kernelCoefficientEmbedding K ι (MvPolynomial.monomial d f) =
      d.prod (fun j n => independentNode K j ^ n) •
        coefficientBaseChange K (FractionRing (MvPolynomial ι K)) f := by
  classical
  rw [MvPolynomial.monomial_eq, map_mul, kernelCoefficientEmbedding_C]
  have hp : kernelCoefficientEmbedding K ι (d.prod (fun j n => MvPolynomial.X j ^ n)) =
      MvPolynomial.C (d.prod (fun j n => independentNode K j ^ n)) := by
    simp only [Finsupp.prod, map_prod, map_pow, kernelCoefficientEmbedding_X]
  rw [hp, mul_comm, MvPolynomial.C_mul']

theorem kernelCoefficientEmbedding_linear (L : SymmetricFunction K →ₗ[K] SymmetricFunction K)
    (M : SymmetricFunction (FractionRing (MvPolynomial ι K)) →ₗ[FractionRing (MvPolynomial ι K)]
      SymmetricFunction (FractionRing (MvPolynomial ι K)))
    (h : ∀ f, coefficientBaseChange K (FractionRing (MvPolynomial ι K)) (L f) =
      M (coefficientBaseChange K (FractionRing (MvPolynomial ι K)) f))
    (P : MvPolynomial ι (SymmetricFunction K)) :
    kernelCoefficientEmbedding K ι (mvPolynomialLinearExtension L P) = M (kernelCoefficientEmbedding K ι P) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial d f =>
    rw [mvPolynomialLinearExtension_monomial, kernelCoefficientEmbedding_monomial,
      kernelCoefficientEmbedding_monomial, map_smul, h]

end LeanSF.FiniteKernel

end

