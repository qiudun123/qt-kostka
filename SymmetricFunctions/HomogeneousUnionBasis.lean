module

public import SymmetricFunctions.PartitionBasis
public import SymmetricFunctions.BasisDiagonalOperator
public import Mathlib.Algebra.DirectSum.Decomposition

/-! Actual homogeneous bases assemble to a basis of the full stable algebra; global diagonal actions agree with their homogeneous restrictions. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def homogeneousUnionBasis (R : Type*) [CommSemiring R] {ι : ℕ → Type*}
    (b : ∀ n, Module.Basis (ι n) R (homogeneousSubmodule R n)) :
    Module.Basis (Σ n, ι n) R (SymmetricFunction R) := by
  letI : DirectSum.Decomposition (homogeneousSubmodule R) := MvPolynomial.weightedDecomposition R Nat.succ
  exact (DirectSum.Decomposition.isInternal (homogeneousSubmodule R)).collectedBasis b

@[simp] theorem homogeneousUnionBasis_apply (R : Type*) [CommSemiring R] {ι : ℕ → Type*}
    (b : ∀ n, Module.Basis (ι n) R (homogeneousSubmodule R n)) (n : ℕ) (i : ι n) :
    homogeneousUnionBasis R b ⟨n, i⟩ = (b n i).val := by
  simp only [homogeneousUnionBasis, DirectSum.IsInternal.collectedBasis_coe]

theorem homogeneousUnionBasis_diagonal_coe (R : Type*) [CommSemiring R] {ι : ℕ → Type*}
    (b : ∀ n, Module.Basis (ι n) R (homogeneousSubmodule R n)) (a : (Σ n, ι n) → R)
    (n : ℕ) (f : homogeneousSubmodule R n) :
    basisDiagonalOperator (homogeneousUnionBasis R b) a f.val =
      (basisDiagonalOperator (b n) (fun i => a ⟨n, i⟩) f).val := by
  have h : (basisDiagonalOperator (homogeneousUnionBasis R b) a).comp (homogeneousSubmodule R n).subtype =
      (homogeneousSubmodule R n).subtype.comp (basisDiagonalOperator (b n) (fun i => a ⟨n, i⟩)) := by
    apply (b n).ext
    intro i
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    rw [← homogeneousUnionBasis_apply R b n i, basisDiagonalOperator_basis,
      basisDiagonalOperator_basis, Submodule.coe_smul, homogeneousUnionBasis_apply]
  exact DFunLike.congr_fun h f

theorem homogeneousUnionBasis_diagonal_isHomogeneous (R : Type*) [CommSemiring R] {ι : ℕ → Type*}
    (b : ∀ n, Module.Basis (ι n) R (homogeneousSubmodule R n)) (a : (Σ n, ι n) → R)
    {n : ℕ} {f : SymmetricFunction R} (hf : IsHomogeneous f n) :
    IsHomogeneous (basisDiagonalOperator (homogeneousUnionBasis R b) a f) n := by
  rw [homogeneousUnionBasis_diagonal_coe R b a n ⟨f, hf⟩]
  exact (basisDiagonalOperator (b n) (fun i => a ⟨n, i⟩) ⟨f, hf⟩).property

end LeanSF.SymmetricFunction
