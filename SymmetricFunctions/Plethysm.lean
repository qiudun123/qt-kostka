module

public import SymmetricFunctions.SymmetricAdams
public import SymmetricFunctions.PowerScale

/-!
# General plethysm over the concrete Q(q,t)

The outer argument is evaluated in power coordinates; its coefficients stay
fixed. The inner argument is acted on by Adams operations, including q ↦ q^n
and t ↦ t^n. Associativity is proved from the concrete Adams composition law.
-/

@[expose] public section

namespace LeanSF.SymmetricFunction

open CoefficientField (RationalFunction symmetricAdams adams)

noncomputable def plethysmRight (g : SymmetricFunction RationalFunction) :
    SymmetricFunction RationalFunction →ₐ[RationalFunction] SymmetricFunction RationalFunction :=
  powerEvaluation RationalFunction (fun n => symmetricAdams n g)

noncomputable def plethysm (f g : SymmetricFunction RationalFunction) : SymmetricFunction RationalFunction :=
  plethysmRight g f

@[simp] theorem plethysm_powerSum (n : ℕ+) (g : SymmetricFunction RationalFunction) :
    plethysm (powerSum RationalFunction n) g = symmetricAdams n g :=
  powerEvaluation_powerSum RationalFunction _ n

@[simp] theorem plethysm_C (r : RationalFunction) (g : SymmetricFunction RationalFunction) :
    plethysm (MvPolynomial.C r) g = MvPolynomial.C r := (plethysmRight g).commutes r

@[simp] theorem plethysm_zero_left (g : SymmetricFunction RationalFunction) : plethysm 0 g = 0 :=
  map_zero (plethysmRight g)

@[simp] theorem plethysm_one_left (g : SymmetricFunction RationalFunction) : plethysm 1 g = 1 :=
  map_one (plethysmRight g)

theorem plethysm_add_left (f₁ f₂ g : SymmetricFunction RationalFunction) :
    plethysm (f₁ + f₂) g = plethysm f₁ g + plethysm f₂ g := map_add (plethysmRight g) f₁ f₂

theorem plethysm_mul_left (f₁ f₂ g : SymmetricFunction RationalFunction) :
    plethysm (f₁ * f₂) g = plethysm f₁ g * plethysm f₂ g := map_mul (plethysmRight g) f₁ f₂

theorem plethysm_smul_left (r : RationalFunction) (f g : SymmetricFunction RationalFunction) :
    plethysm (r • f) g = r • plethysm f g := map_smul (plethysmRight g) r f

@[simp] theorem plethysm_powerSum_one_left (g : SymmetricFunction RationalFunction) :
    plethysm (powerSum RationalFunction 1) g = g := by
  rw [plethysm_powerSum, CoefficientField.symmetricAdams_one, RingHom.id_apply]

@[simp] theorem plethysm_powerSum_one_right (f : SymmetricFunction RationalFunction) :
    plethysm f (powerSum RationalFunction 1) = f := by
  have heq : plethysmRight (powerSum RationalFunction 1) =
      AlgHom.id RationalFunction (SymmetricFunction RationalFunction) := by
    apply power_algHom_ext
    intro k
    change plethysm (powerSum RationalFunction k) (powerSum RationalFunction 1) = powerSum RationalFunction k
    rw [plethysm_powerSum, CoefficientField.symmetricAdams_powerSum, mul_one]
  exact DFunLike.congr_fun heq f

theorem symmetricAdams_plethysm (n : ℕ+) (f g : SymmetricFunction RationalFunction) :
    symmetricAdams n (plethysm f g) = plethysm (symmetricAdams n f) g := by
  have heq : (symmetricAdams n).comp (plethysmRight g).toRingHom =
      (plethysmRight g).toRingHom.comp (symmetricAdams n) := by
    apply power_ringHom_ext
    · intro r
      change symmetricAdams n (plethysm (MvPolynomial.C r) g) =
        plethysm (symmetricAdams n (MvPolynomial.C r)) g
      rw [plethysm_C, CoefficientField.symmetricAdams_C, plethysm_C]
    · intro k
      change symmetricAdams n (plethysm (powerSum RationalFunction k) g) =
        plethysm (symmetricAdams n (powerSum RationalFunction k)) g
      rw [plethysm_powerSum, CoefficientField.symmetricAdams_powerSum, plethysm_powerSum]
      exact (DFunLike.congr_fun (CoefficientField.symmetricAdams_mul n k) g).symm
  exact DFunLike.congr_fun heq f

theorem plethysm_assoc (f g u : SymmetricFunction RationalFunction) :
    plethysm (plethysm f g) u = plethysm f (plethysm g u) := by
  have heq : (plethysmRight u).comp (plethysmRight g) = plethysmRight (plethysm g u) := by
    apply power_algHom_ext
    intro k
    change plethysm (plethysm (powerSum RationalFunction k) g) u =
      plethysm (powerSum RationalFunction k) (plethysm g u)
    rw [plethysm_powerSum, plethysm_powerSum]
    exact (symmetricAdams_plethysm k g u).symm
  exact DFunLike.congr_fun heq f

theorem plethysmRight_scalar_powerSum_one (r : RationalFunction) :
    plethysmRight (r • powerSum RationalFunction 1) =
      powerScale RationalFunction (fun n => adams n r) := by
  apply power_algHom_ext
  intro k
  change plethysm (powerSum RationalFunction k) (r • powerSum RationalFunction 1) = _
  rw [plethysm_powerSum, powerScale_powerSum, CoefficientField.symmetricAdams_smul,
    CoefficientField.symmetricAdams_powerSum, mul_one]

end LeanSF.SymmetricFunction
