module

public import SymmetricFunctions.ModifiedMacdonaldBasis
public import SymmetricFunctions.HomogeneousUnionBasis
import all Mathlib.RingTheory.OreLocalization.Basic

/-! The actual classical basis on the full stable algebra and its genuine spectral algebra of diagonal endomorphisms. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

@[expose] noncomputable def modifiedMacdonaldGlobalBasis :
    Module.Basis (Σ n, Nat.Partition n) RationalFunction Symmetric := by
  with_unfolding_all
    exact homogeneousUnionBasis RationalFunction modifiedMacdonaldBasis

@[simp] theorem modifiedMacdonaldGlobalBasis_apply (n : ℕ) (μ : Nat.Partition n) :
    modifiedMacdonaldGlobalBasis ⟨n, μ⟩ = modifiedMacdonald μ := by
  with_unfolding_all
    exact homogeneousUnionBasis_apply RationalFunction modifiedMacdonaldBasis n μ

@[expose] noncomputable def modifiedMacdonaldSpectral :
    ((Σ n, Nat.Partition n) → RationalFunction) →ₐ[RationalFunction] Module.End RationalFunction Symmetric := by
  with_unfolding_all
    exact basisDiagonalAlgHom modifiedMacdonaldGlobalBasis

@[simp] theorem modifiedMacdonaldSpectral_modifiedMacdonald
    (a : (Σ n, Nat.Partition n) → RationalFunction) {n : ℕ} (μ : Nat.Partition n) :
    modifiedMacdonaldSpectral a (modifiedMacdonald μ) = a ⟨n, μ⟩ • modifiedMacdonald μ := by
  with_unfolding_all
    rw [← modifiedMacdonaldGlobalBasis_apply]
    exact basisDiagonalOperator_basis modifiedMacdonaldGlobalBasis a ⟨n, μ⟩

theorem modifiedMacdonaldSpectral_homogeneous_coe (a : (Σ n, Nat.Partition n) → RationalFunction)
    (n : ℕ) (f : homogeneousSubmodule RationalFunction n) :
    modifiedMacdonaldSpectral a f.val =
      (basisDiagonalOperator (modifiedMacdonaldBasis n) (fun μ => a ⟨n, μ⟩) f).val := by
  with_unfolding_all
    exact homogeneousUnionBasis_diagonal_coe RationalFunction modifiedMacdonaldBasis a n f

theorem modifiedMacdonaldSpectral_isHomogeneous (a : (Σ n, Nat.Partition n) → RationalFunction)
    {n : ℕ} {f : Symmetric} (hf : IsHomogeneous f n) :
    IsHomogeneous (modifiedMacdonaldSpectral a f) n := by
  with_unfolding_all
    exact homogeneousUnionBasis_diagonal_isHomogeneous RationalFunction modifiedMacdonaldBasis a hf

theorem modifiedMacdonaldSpectral_commute (a c : (Σ n, Nat.Partition n) → RationalFunction) :
    Commute (modifiedMacdonaldSpectral a) (modifiedMacdonaldSpectral c) := by
  with_unfolding_all
    exact basisDiagonalOperator_commute modifiedMacdonaldGlobalBasis a c

@[expose] noncomputable def modifiedMacdonaldSpectralEquiv
    (u : (Σ n, Nat.Partition n) → RationalFunctionˣ) : Symmetric ≃ₗ[RationalFunction] Symmetric := by
  with_unfolding_all
    exact basisDiagonalEquiv modifiedMacdonaldGlobalBasis u

@[simp] theorem modifiedMacdonaldSpectralEquiv_apply
    (u : (Σ n, Nat.Partition n) → RationalFunctionˣ) (f : Symmetric) :
    modifiedMacdonaldSpectralEquiv u f = modifiedMacdonaldSpectral (fun μ => (u μ : RationalFunction)) f := rfl

@[simp] theorem modifiedMacdonaldSpectralEquiv_symm_apply
    (u : (Σ n, Nat.Partition n) → RationalFunctionˣ) (f : Symmetric) :
    (modifiedMacdonaldSpectralEquiv u).symm f =
      modifiedMacdonaldSpectral (fun μ => ((u μ)⁻¹ : RationalFunctionˣ)) f := rfl

theorem D0_eq_modifiedMacdonaldSpectral :
    D0 = modifiedMacdonaldSpectral (fun μ => partitionCandidateEigenvalue μ.2) := by
  with_unfolding_all
    apply modifiedMacdonaldGlobalBasis.ext
    rintro ⟨n, μ⟩
    rw [modifiedMacdonaldGlobalBasis_apply, modifiedMacdonaldSpectral_modifiedMacdonald,
      modifiedMacdonald_eigenvalue]

end LeanSF.CoefficientField
