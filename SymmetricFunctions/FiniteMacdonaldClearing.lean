module

public import SymmetricFunctions.FiniteMonomialBasis
public import SymmetricFunctions.FiniteMacdonaldDifference
public import SymmetricFunctions.ClearedDifferenceAction

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## FiniteHomogeneousPolynomial -/

section

/-! The concrete underlying-polynomial map for finite symmetric homogeneous components. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def finiteHomogeneousPolynomial (R : Type*) [CommSemiring R] (N n : ℕ) :
    finiteHomogeneousSubmodule R N n →ₗ[R] MvPolynomial (Fin N) R :=
  (MvPolynomial.symmetricSubalgebra (Fin N) R).val.toLinearMap.comp
    (finiteHomogeneousSubmodule R N n).subtype

@[simp] theorem finiteHomogeneousPolynomial_apply (R : Type*) [CommSemiring R] (N n : ℕ)
    (f : finiteHomogeneousSubmodule R N n) :
    finiteHomogeneousPolynomial R N n f = f.val.val := rfl

theorem finiteHomogeneousPolynomial_injective (R : Type*) [CommSemiring R] (N n : ℕ) :
    Function.Injective (finiteHomogeneousPolynomial R N n) := by
  intro f g h
  exact Subtype.ext (Subtype.ext h)

@[simp] theorem finiteHomogeneousPolynomial_monomialBasis (R : Type*) [CommRing R]
    (N n : ℕ) (hn : n ≤ N) (μ : Nat.Partition n) :
    finiteHomogeneousPolynomial R N n (finiteMonomialBasis R N n hn μ) =
      MvPolynomial.msymm (Fin N) R μ :=
  finiteMonomialBasis_coe R N n hn μ

end LeanSF.SymmetricFunction

end

/-! ## FiniteMacdonaldHomogeneous -/

section

/-! In the faithful range, the actual rational difference expression is an actual homogeneous symmetric polynomial endomorphism with the transposed D0 matrix. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel

noncomputable def finiteMacdonaldHomogeneous (N n : ℕ) (hn : n ≤ N) (i : Fin 2) :
    finiteHomogeneousSubmodule RationalFunction N n →ₗ[RationalFunction]
      finiteHomogeneousSubmodule RationalFunction N n := by
  classical
  exact Matrix.toLin (finiteMonomialBasis RationalFunction N n hn)
    (finiteMonomialBasis RationalFunction N n hn) (macdonaldDParameterMatrix i 0 n).transpose

theorem finiteMacdonaldHomogeneous_basis (N n : ℕ) (hn : n ≤ N) (i : Fin 2)
    (μ : Nat.Partition n) :
    finiteMacdonaldHomogeneous N n hn i (finiteMonomialBasis RationalFunction N n hn μ) =
      ∑ ν : Nat.Partition n, macdonaldDParameterMatrix i 0 n μ ν •
        finiteMonomialBasis RationalFunction N n hn ν := by
  classical
  rw [finiteMacdonaldHomogeneous, Matrix.toLin_self]
  rfl

theorem finiteMacdonaldHomogeneous_matrix (N n : ℕ) (hn : n ≤ N) (i : Fin 2) :
    LinearMap.toMatrix (finiteMonomialBasis RationalFunction N n hn)
      (finiteMonomialBasis RationalFunction N n hn) (finiteMacdonaldHomogeneous N n hn i) =
        (macdonaldDParameterMatrix i 0 n).transpose := by
  classical
  rw [finiteMacdonaldHomogeneous, LinearMap.toMatrix_toLin]

theorem finiteMacdonaldHomogeneous_actual_difference (N n : ℕ) (hn : n ≤ N) (i : Fin 2)
    (f : finiteHomogeneousSubmodule RationalFunction N n) :
    finiteMacdonaldDifference (Fin N) i (finiteHomogeneousPolynomial RationalFunction N n f) =
      MvPolynomial.aeval (independentNode RationalFunction)
        (finiteHomogeneousPolynomial RationalFunction N n (finiteMacdonaldHomogeneous N n hn i f)) := by
  let J := finiteHomogeneousPolynomial RationalFunction N n
  have h : (finiteMacdonaldDifference (Fin N) i).comp J =
      (MvPolynomial.aeval (R := RationalFunction) (independentNode RationalFunction)).toLinearMap.comp
        (J.comp (finiteMacdonaldHomogeneous N n hn i)) := by
    apply (finiteMonomialBasis RationalFunction N n hn).ext
    intro μ
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    change finiteMacdonaldDifference (Fin N) i
        (finiteHomogeneousPolynomial RationalFunction N n (finiteMonomialBasis RationalFunction N n hn μ)) =
      MvPolynomial.aeval (independentNode RationalFunction)
        (finiteHomogeneousPolynomial RationalFunction N n
          (finiteMacdonaldHomogeneous N n hn i (finiteMonomialBasis RationalFunction N n hn μ)))
    rw [finiteHomogeneousPolynomial_monomialBasis, finiteMacdonaldHomogeneous_basis, map_sum]
    simp only [map_smul, finiteHomogeneousPolynomial_monomialBasis, map_sum]
    simp only [Algebra.smul_def]
    exact finiteMacdonaldDifference_msymm (Fin N) i μ
  exact DFunLike.congr_fun h f

theorem finiteMacdonaldHomogeneous_unique (N n : ℕ) (hn : n ≤ N) (i : Fin 2)
    (f g : finiteHomogeneousSubmodule RationalFunction N n)
    (hg : finiteMacdonaldDifference (Fin N) i (finiteHomogeneousPolynomial RationalFunction N n f) =
      MvPolynomial.aeval (independentNode RationalFunction)
        (finiteHomogeneousPolynomial RationalFunction N n g)) :
    g = finiteMacdonaldHomogeneous N n hn i f := by
  apply finiteHomogeneousPolynomial_injective RationalFunction N n
  apply independentNode_aeval_injective (K := RationalFunction)
  rw [← hg, finiteMacdonaldHomogeneous_actual_difference]

end LeanSF.CoefficientField

end

/-! ## FiniteMacdonaldClearing -/

section

/-! Actual polynomial common-denominator identities for the proved finite D0 action and its actual matrix representatives. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel

variable (σ : Type*) [Fintype σ] [DecidableEq σ]

theorem finiteMacdonaldDifference_clearing_evaluation (i : Fin 2) (P : MvPolynomial σ RationalFunction) :
    MvPolynomial.aeval (independentNode RationalFunction)
        (clearedDifferenceAction RationalFunction (Finset.univ : Finset σ) (parameter i) (parameter i.rev) P) =
      MvPolynomial.aeval (independentNode RationalFunction)
        (commonDifferenceDenominator Finset.univ (MvPolynomial.X : σ → MvPolynomial σ RationalFunction)) *
          finiteMacdonaldDifference σ i P := by
  rw [finiteMacdonaldDifference_apply, aeval_commonDifferenceDenominator]
  simpa only [Finset.card_univ] using aeval_clearedDifferenceAction RationalFunction
    (Finset.univ : Finset σ) (parameter i) (parameter i.rev) P

theorem finiteMacdonaldDifference_cleared (i : Fin 2) (P Q : MvPolynomial σ RationalFunction)
    (h : finiteMacdonaldDifference σ i P = MvPolynomial.aeval (independentNode RationalFunction) Q) :
    commonDifferenceDenominator Finset.univ MvPolynomial.X * Q =
      clearedDifferenceAction RationalFunction (Finset.univ : Finset σ) (parameter i) (parameter i.rev) P := by
  apply independentNode_aeval_injective (K := RationalFunction)
  rw [map_mul, finiteMacdonaldDifference_clearing_evaluation, h]

theorem finiteMacdonaldDifference_matrix_cleared (i : Fin 2) {n : ℕ} (μ : Nat.Partition n) :
    commonDifferenceDenominator Finset.univ MvPolynomial.X *
        (∑ ν : Nat.Partition n, MvPolynomial.C (macdonaldDParameterMatrix i 0 n μ ν) *
          MvPolynomial.msymm σ RationalFunction ν) =
      clearedDifferenceAction RationalFunction (Finset.univ : Finset σ) (parameter i) (parameter i.rev)
        (MvPolynomial.msymm σ RationalFunction μ) :=
  finiteMacdonaldDifference_cleared σ i _ _ (finiteMacdonaldDifference_msymm_polynomial σ i μ)

theorem finiteMacdonaldHomogeneous_cleared (N n : ℕ) (hn : n ≤ N) (i : Fin 2)
    (f : finiteHomogeneousSubmodule RationalFunction N n) :
    commonDifferenceDenominator Finset.univ MvPolynomial.X *
        finiteHomogeneousPolynomial RationalFunction N n (finiteMacdonaldHomogeneous N n hn i f) =
      clearedDifferenceAction RationalFunction (Finset.univ : Finset (Fin N)) (parameter i) (parameter i.rev)
        (finiteHomogeneousPolynomial RationalFunction N n f) :=
  finiteMacdonaldDifference_cleared (Fin N) i _ _ (finiteMacdonaldHomogeneous_actual_difference N n hn i f)

end LeanSF.CoefficientField

end

