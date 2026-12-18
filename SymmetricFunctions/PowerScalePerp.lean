module

public import SymmetricFunctions.OmegaHall

/-! Hall adjoints conjugate concretely under invertible diagonal power substitutions. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem hallForm_powerScaleEquiv_symm_adjoint (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (f g : SymmetricFunction R) :
    hallForm R ((powerScaleEquiv R a).symm f) g =
      hallForm R f ((powerScaleEquiv R a).symm g) :=
  hallForm_powerScale_adjoint R (fun k => (((a k)⁻¹ : Rˣ) : R)) f g

theorem powerScaleEquiv_perp (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (f g : SymmetricFunction R) :
    perp R (powerScaleEquiv R a f) g =
      (powerScaleEquiv R a).symm (perp R f (powerScaleEquiv R a g)) := by
  let E := powerScaleEquiv R a
  change perp R (E f) g = E.symm (perp R f (E g))
  apply hallForm_right_ext R
  intro x
  calc
    hallForm R x (perp R (E f) g) = hallForm R (E f * x) g := (perp_adjoint R _ _ _).symm
    _ = hallForm R (E (f * E.symm x)) g := by rw [map_mul E, E.apply_symm_apply]
    _ = hallForm R (f * E.symm x) (E g) := hallForm_powerScaleEquiv_adjoint R a _ _
    _ = hallForm R (E.symm x) (perp R f (E g)) := perp_adjoint R _ _ _
    _ = hallForm R x (E.symm (perp R f (E g))) :=
      hallForm_powerScaleEquiv_symm_adjoint R a _ _

theorem omega_powerScaleEquiv (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (f : SymmetricFunction R) :
    omega R (powerScaleEquiv R a f) = powerScaleEquiv R a (omega R f) := by
  have he : (omega R).toAlgHom.comp (powerScaleEquiv R a).toAlgHom =
      (powerScaleEquiv R a).toAlgHom.comp (omega R).toAlgHom := by
    apply power_algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, powerScaleEquiv_powerSum,
      map_smul, omega_powerSum, smul_smul, mul_comm]
  exact DFunLike.congr_fun he f

end LeanSF.SymmetricFunction
