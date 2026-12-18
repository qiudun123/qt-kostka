module

public import SymmetricFunctions.PartitionExponent
public import SymmetricFunctions.GradedCoordinates
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! Partition-indexed bases of homogeneous stable symmetric functions. -/

@[expose] public section

open Module

namespace LeanSF.SymmetricFunction

abbrev homogeneousSubmodule (R : Type*) [CommSemiring R] (n : ℕ) :
    Submodule R (SymmetricFunction R) := MvPolynomial.weightedHomogeneousSubmodule R Nat.succ n

noncomputable def homogeneousCoefficientEquiv (R : Type*) [CommSemiring R] (n : ℕ) :
    homogeneousSubmodule R n ≃ₗ[R] {s : ℕ →₀ ℕ // Finsupp.weight Nat.succ s = n} →₀ R :=
  (LinearEquiv.ofEq _ _ (MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported R Nat.succ n)).trans
    (AddMonoidAlgebra.supportedEquivFinsupp _)

theorem homogeneousCoefficientEquiv_symm_single (R : Type*) [CommSemiring R] (n : ℕ)
    (s : {s : ℕ →₀ ℕ // Finsupp.weight Nat.succ s = n}) (r : R) :
    ((homogeneousCoefficientEquiv R n).symm (Finsupp.single s r)).val = MvPolynomial.monomial s.val r := by
  classical
  simp only [homogeneousCoefficientEquiv, LinearEquiv.symm_trans_apply,
    LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
  change AddMonoidAlgebra.ofCoeff
      (((Finsupp.supportedEquivFinsupp (M := R) (R := R) {s : ℕ →₀ ℕ | Finsupp.weight Nat.succ s = n}).symm
        (Finsupp.single s r)).val) = AddMonoidAlgebra.ofCoeff (Finsupp.single s.val r)
  exact congrArg AddMonoidAlgebra.ofCoeff (Finsupp.supportedEquivFinsupp_symm_single _ s r)

noncomputable def homogeneousMonomialBasis (R : Type*) [CommSemiring R] (n : ℕ) :
    Basis {s : ℕ →₀ ℕ // Finsupp.weight Nat.succ s = n} R (homogeneousSubmodule R n) :=
  Finsupp.basisSingleOne.map (homogeneousCoefficientEquiv R n).symm

noncomputable def elementaryBasis (R : Type*) [CommSemiring R] (n : ℕ) :
    Basis (Nat.Partition n) R (homogeneousSubmodule R n) :=
  (homogeneousMonomialBasis R n).reindex (partitionExponentEquiv n).symm

instance homogeneousModuleFree (R : Type*) [CommSemiring R] (n : ℕ) :
    Module.Free R (homogeneousSubmodule R n) := Module.Free.of_basis (elementaryBasis R n)

instance homogeneousModuleFinite (R : Type*) [CommSemiring R] (n : ℕ) :
    Module.Finite R (homogeneousSubmodule R n) := Module.Finite.of_basis (elementaryBasis R n)

theorem elementaryBasis_coe (R : Type*) [CommSemiring R] (n : ℕ) (μ : Nat.Partition n) :
    (elementaryBasis R n μ).val = MvPolynomial.monomial (partitionExponent μ) 1 := by
  simp only [elementaryBasis, Basis.reindex_apply, Equiv.symm_symm, homogeneousMonomialBasis,
    Basis.map_apply, Finsupp.coe_basisSingleOne, homogeneousCoefficientEquiv_symm_single,
    partitionExponentEquiv]
  rfl

noncomputable def homogeneousPowerEquiv (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    homogeneousSubmodule R n ≃ₗ[R] homogeneousSubmodule R n where
  toFun f := ⟨powerSumAlgEquiv R f.val, powerSumAlgEquiv_isHomogeneous R f.property⟩
  invFun f := ⟨(powerSumAlgEquiv R).symm f.val, powerSumAlgEquiv_symm_isHomogeneous R f.property⟩
  left_inv f := Subtype.ext ((powerSumAlgEquiv R).symm_apply_apply f.val)
  right_inv f := Subtype.ext ((powerSumAlgEquiv R).apply_symm_apply f.val)
  map_add' f g := Subtype.ext (map_add (powerSumAlgEquiv R) f.val g.val)
  map_smul' r f := Subtype.ext (map_smul (powerSumAlgEquiv R) r f.val)

noncomputable def powerBasis (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    Basis (Nat.Partition n) R (homogeneousSubmodule R n) :=
  (elementaryBasis R n).map (homogeneousPowerEquiv R n)

theorem powerBasis_coe (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) (μ : Nat.Partition n) :
    (powerBasis R n μ).val = powerSumAlgEquiv R (MvPolynomial.monomial (partitionExponent μ) 1) := by
  simp only [powerBasis, Basis.map_apply]
  change powerSumAlgEquiv R (elementaryBasis R n μ).val = _
  rw [elementaryBasis_coe]

end LeanSF.SymmetricFunction
