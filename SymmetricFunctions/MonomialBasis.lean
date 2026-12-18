module

public import SymmetricFunctions.FiniteMonomialBasis
public import SymmetricFunctions.MonomialRestriction

/-! Stable monomial symmetric functions and their actual semantics in every finite alphabet. -/

@[expose] public section

open Module

namespace LeanSF.SymmetricFunction

noncomputable def monomialSymmetric (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    SymmetricFunction R :=
  ((homogeneousSpecializationEquiv R n n le_rfl).symm (finiteMonomialElement R n μ)).val

theorem monomialSymmetric_isHomogeneous (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    IsHomogeneous (monomialSymmetric R μ) n :=
  ((homogeneousSpecializationEquiv R n n le_rfl).symm (finiteMonomialElement R n μ)).property

theorem specialize_monomialSymmetric_self (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    (specialize R n (monomialSymmetric R μ)).val = MvPolynomial.msymm (Fin n) R μ :=
  congrArg Subtype.val (specialize_homogeneousSpecializationEquiv_symm R n n le_rfl
    (finiteMonomialElement R n μ))

theorem specialize_monomialSymmetric (R : Type*) [CommRing R] (N : ℕ)
    {n : ℕ} (μ : Nat.Partition n) :
    (specialize R N (monomialSymmetric R μ)).val = MvPolynomial.msymm (Fin N) R μ := by
  by_cases hnN : n ≤ N
  · let f : Fin n → Fin N := Fin.castLE hnN
    have hf : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      exact congrArg (fun k : Fin N => k.val) hij
    let p : finiteHomogeneousSubmodule R N n :=
      ⟨specialize R N (monomialSymmetric R μ),
        specialize_isHomogeneous R (monomialSymmetric_isHomogeneous R μ) N⟩
    have heq : p = finiteMonomialElement R N μ := by
      apply killCompl_injOn_homogeneous_symmetric R le_rfl f hf
      change MvPolynomial.killCompl hf (specialize R N (monomialSymmetric R μ)).val =
        MvPolynomial.killCompl hf (MvPolynomial.msymm (Fin N) R μ)
      rw [killCompl_specialize, killCompl_msymm, specialize_monomialSymmetric_self]
    exact congrArg (fun x => x.val.val) heq
  · have hNn : N ≤ n := by omega
    let f : Fin N → Fin n := Fin.castLE hNn
    have hf : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      exact congrArg (fun k : Fin n => k.val) hij
    rw [← killCompl_specialize R f hf, specialize_monomialSymmetric_self, killCompl_msymm]

noncomputable def monomialBasis (R : Type*) [CommRing R] (n : ℕ) :
    Basis (Nat.Partition n) R (homogeneousSubmodule R n) :=
  (finiteMonomialBasis R n n le_rfl).map (homogeneousSpecializationEquiv R n n le_rfl).symm

theorem monomialBasis_coe (R : Type*) [CommRing R] (n : ℕ) (μ : Nat.Partition n) :
    (monomialBasis R n μ).val = monomialSymmetric R μ := by
  simp only [monomialBasis, Basis.map_apply, finiteMonomialBasis_apply]
  rfl

theorem monomial_linearIndependent (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent R (fun μ : Nat.Partition n => monomialSymmetric R μ) := by
  have h := (monomialBasis R n).linearIndependent.map'
    (homogeneousSubmodule R n).subtype (Submodule.ker_subtype _)
  simpa only [Function.comp_def, Submodule.subtype_apply, monomialBasis_coe] using h

theorem monomial_span (R : Type*) [CommRing R] (n : ℕ) :
    Submodule.span R (Set.range (fun μ : Nat.Partition n => monomialSymmetric R μ)) =
      homogeneousSubmodule R n := by
  have h := congrArg (Submodule.map (homogeneousSubmodule R n).subtype) (monomialBasis R n).span_eq
  simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def, Submodule.subtype_apply,
    monomialBasis_coe, Submodule.map_top, Submodule.range_subtype] using h

theorem monomialBasis_repr (R : Type*) [CommRing R] (n : ℕ)
    (f : homogeneousSubmodule R n) (μ : Nat.Partition n) :
    (monomialBasis R n).repr f μ =
      (specialize R n f.val).val.coeff (partitionAlphabetSym n μ le_rfl).val.toFinsupp := by
  change (finiteMonomialBasis R n n le_rfl).repr
    (homogeneousSpecializationEquiv R n n le_rfl f) μ = _
  rw [finiteMonomialBasis_repr]
  rfl

end LeanSF.SymmetricFunction
