module

public import SymmetricFunctions.BasisTranspose
public import SymmetricFunctions.HallDuality
public import SymmetricFunctions.SchurHall

/-! Actual homogeneous Hall transposes use the genuine complete/monomial dual bases. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def homogeneousHallForm (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    LinearMap.BilinForm R (homogeneousSubmodule R n) :=
  (hallForm R).compl₁₂ (homogeneousSubmodule R n).subtype (homogeneousSubmodule R n).subtype

@[simp] theorem homogeneousHallForm_apply (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)
    (f g : homogeneousSubmodule R n) : homogeneousHallForm R n f g = hallForm R f.val g.val := rfl

theorem homogeneousHallForm_complete_monomial (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) (μ ν : Nat.Partition n) :
    homogeneousHallForm R n (completeBasis R n μ) (monomialBasis R n ν) = if μ = ν then 1 else 0 := by
  rw [homogeneousHallForm_apply, completeBasis_eq_product, monomialBasis_coe,
    hallForm_completeProduct_monomialSymmetric]

noncomputable def hallTransposeEnd (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) (A : Module.End R (homogeneousSubmodule R n)) :
    Module.End R (homogeneousSubmodule R n) :=
  dualBasisTranspose (completeBasis R n) (monomialBasis R n) A

theorem hallTransposeEnd_monomialBasis (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) (A : Module.End R (homogeneousSubmodule R n)) (μ : Nat.Partition n) :
    hallTransposeEnd R n A (monomialBasis R n μ) =
      ∑ ν : Nat.Partition n, (completeBasis R n).repr (A (completeBasis R n ν)) μ • monomialBasis R n ν :=
  dualBasisTranspose_basis _ _ A μ

theorem hallTransposeEnd_adjoint (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) (A : Module.End R (homogeneousSubmodule R n)) (f g : homogeneousSubmodule R n) :
    hallForm R (A f).val g.val = hallForm R f.val (hallTransposeEnd R n A g).val :=
  dualBasisTranspose_adjoint (completeBasis R n) (monomialBasis R n) (homogeneousHallForm R n)
    (homogeneousHallForm_complete_monomial R n) A f g

theorem homogeneousHallForm_schur_schur (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) (μ ν : Nat.Partition n) :
    homogeneousHallForm R n (schurBasis R n μ) (schurBasis R n ν) = if μ = ν then 1 else 0 := by
  rw [homogeneousHallForm_apply, schurBasis_coe, schurBasis_coe, hallForm_schur_schur]

theorem schur_eigenaction_of_hallTranspose (R : Type*) [CommRing R] [Algebra ℚ R]
    (n : ℕ) (A : Module.End R (homogeneousSubmodule R n)) (eigenvalue : Nat.Partition n → R)
    (hT : ∀ μ, hallTransposeEnd R n A (schurBasis R n μ) = eigenvalue μ • schurBasis R n μ)
    (μ : Nat.Partition n) : A (schurBasis R n μ) = eigenvalue μ • schurBasis R n μ :=
  eigenaction_of_orthonormal_adjoint (schurBasis R n) (homogeneousHallForm R n)
    (homogeneousHallForm_schur_schur R n) A (hallTransposeEnd R n A)
    (hallTransposeEnd_adjoint R n A) eigenvalue hT μ

end LeanSF.SymmetricFunction
