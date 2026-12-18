module

public import SymmetricFunctions.GradedCoordinates
public import SymmetricFunctions.PartitionBasis

/-! Actual unit power substitutions restrict to linear equivalences of every homogeneous component. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def homogeneousPowerScaleEquiv (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (n : ℕ) : homogeneousSubmodule R n ≃ₗ[R] homogeneousSubmodule R n where
  toFun f := ⟨powerScaleEquiv R a f.val, powerScaleEquiv_isHomogeneous R a f.property⟩
  invFun f := ⟨(powerScaleEquiv R a).symm f.val, powerScaleEquiv_symm_isHomogeneous R a f.property⟩
  left_inv f := Subtype.ext ((powerScaleEquiv R a).symm_apply_apply f.val)
  right_inv f := Subtype.ext ((powerScaleEquiv R a).apply_symm_apply f.val)
  map_add' f g := Subtype.ext (map_add (powerScaleEquiv R a) f.val g.val)
  map_smul' r f := Subtype.ext (map_smul (powerScaleEquiv R a) r f.val)

theorem homogeneousPowerScaleEquiv_coe (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (n : ℕ) (f : homogeneousSubmodule R n) :
    (homogeneousPowerScaleEquiv R a n f).val = powerScaleEquiv R a f.val := rfl

theorem homogeneousPowerScaleEquiv_symm_coe (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (n : ℕ) (f : homogeneousSubmodule R n) :
    ((homogeneousPowerScaleEquiv R a n).symm f).val = (powerScaleEquiv R a).symm f.val := rfl

end LeanSF.SymmetricFunction
