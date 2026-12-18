module

public import SymmetricFunctions.PowerSumCoordinates

/-! Diagonal power-sum substitutions and their inverses over Q-algebras. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def powerScale (R : Type*) [CommRing R] [Algebra ℚ R] (a : ℕ+ → R) :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  powerEvaluation R (fun k => a k • powerSum R k)

@[simp] theorem powerScale_powerSum (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → R) (k : ℕ+) : powerScale R a (powerSum R k) = a k • powerSum R k :=
  powerEvaluation_powerSum R _ k

theorem powerScale_one (R : Type*) [CommRing R] [Algebra ℚ R] :
    powerScale R (fun _ => 1) = AlgHom.id R (SymmetricFunction R) := by
  apply power_algHom_ext
  intro k
  simp only [powerScale_powerSum, one_smul, AlgHom.id_apply]

theorem powerScale_comp (R : Type*) [CommRing R] [Algebra ℚ R] (a b : ℕ+ → R) :
    (powerScale R a).comp (powerScale R b) = powerScale R (fun k => a k * b k) := by
  apply power_algHom_ext
  intro k
  simp only [AlgHom.comp_apply, powerScale_powerSum, map_smul, smul_smul, mul_comm]

/-- Scaling each actual p_n by a unit gives a proved algebra automorphism. -/
noncomputable def powerScaleEquiv (R : Type*) [CommRing R] [Algebra ℚ R] (a : ℕ+ → Rˣ) :
    SymmetricFunction R ≃ₐ[R] SymmetricFunction R :=
  AlgEquiv.ofAlgHom (powerScale R (fun k => (a k : R)))
    (powerScale R (fun k => ((a k)⁻¹ : Rˣ)))
    (by
      apply power_algHom_ext
      intro k
      simp only [AlgHom.comp_apply, powerScale_powerSum, map_smul, smul_smul,
        Units.inv_mul, one_smul, AlgHom.id_apply])
    (by
      apply power_algHom_ext
      intro k
      simp only [AlgHom.comp_apply, powerScale_powerSum, map_smul, smul_smul,
        Units.mul_inv, one_smul, AlgHom.id_apply])

@[simp] theorem powerScaleEquiv_powerSum (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℕ+) : powerScaleEquiv R a (powerSum R k) = (a k : R) • powerSum R k := by
  change powerScale R (fun j => (a j : R)) (powerSum R k) = _
  exact powerScale_powerSum R _ k

@[simp] theorem powerScaleEquiv_symm_powerSum (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℕ+) : (powerScaleEquiv R a).symm (powerSum R k) =
      (((a k)⁻¹ : Rˣ) : R) • powerSum R k := by
  change powerScale R (fun j => (((a j)⁻¹ : Rˣ) : R)) (powerSum R k) = _
  exact powerScale_powerSum R _ k

end LeanSF.SymmetricFunction
