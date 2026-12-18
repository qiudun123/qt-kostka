module

public import SymmetricFunctions.PowerScaleAdjoint
public import SymmetricFunctions.OmegaPowerSum
public import SymmetricFunctions.HallPerp

/-! Omega is an isometry of the actual full Hall form, with concrete adjoint compatibility. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem omega_eq_powerScale (R : Type*) [CommRing R] [Algebra ℚ R] :
    (omega R).toAlgHom = powerScale R (fun k => (-1 : R) ^ ((k : ℕ) - 1)) := by
  apply power_algHom_ext
  intro k
  simp only [AlgEquiv.coe_toAlgHom, omega_powerSum, powerScale_powerSum]

theorem hallForm_omega_adjoint (R : Type*) [CommRing R] [Algebra ℚ R]
    (f g : SymmetricFunction R) : hallForm R (omega R f) g = hallForm R f (omega R g) := by
  have h := hallForm_powerScale_adjoint R (fun k => (-1 : R) ^ ((k : ℕ) - 1)) f g
  simpa only [← omega_eq_powerScale, AlgEquiv.coe_toAlgHom] using h

theorem hallForm_omega_omega (R : Type*) [CommRing R] [Algebra ℚ R]
    (f g : SymmetricFunction R) : hallForm R (omega R f) (omega R g) = hallForm R f g := by
  rw [hallForm_omega_adjoint]
  have hg : omega R (omega R g) = g := by exact (omega R).left_inv g
  rw [hg]

theorem omega_perp (R : Type*) [CommRing R] [Algebra ℚ R]
    (f g : SymmetricFunction R) :
    omega R (perp R f g) = perp R (omega R f) (omega R g) := by
  apply hallForm_right_ext R
  intro x
  rw [← hallForm_omega_adjoint, ← perp_adjoint, ← perp_adjoint,
    ← hallForm_omega_adjoint R (omega R f * x) g]
  rw [map_mul (omega R)]
  have hf : omega R (omega R f) = f := by exact (omega R).left_inv f
  rw [hf]

end LeanSF.SymmetricFunction
