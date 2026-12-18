module

public import SymmetricFunctions.MacdonaldPlethysm
public import SymmetricFunctions.PerpGrading

/-! Actual multiplication adjoints for the full Macdonald and star forms. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def macdonaldPerp : Symmetric →ₗ[RationalFunction] (Symmetric →ₗ[RationalFunction] Symmetric) :=
  (perp RationalFunction).comp macdonaldScale.toLinearEquiv.toLinearMap

noncomputable def starPerp : Symmetric →ₗ[RationalFunction] (Symmetric →ₗ[RationalFunction] Symmetric) :=
  (perp RationalFunction).comp starScale.toLinearEquiv.toLinearMap

theorem macdonaldPerp_apply (f g : Symmetric) :
    macdonaldPerp f g = perp RationalFunction (macdonaldScale f) g := rfl

theorem starPerp_apply (f g : Symmetric) :
    starPerp f g = perp RationalFunction (starScale f) g := rfl

theorem macdonaldPerp_adjoint (f h g : Symmetric) :
    macdonaldForm (f * h) g = macdonaldForm h (macdonaldPerp f g) := by
  rw [macdonaldForm_apply, map_mul macdonaldScale, perp_adjoint]
  rfl

theorem starPerp_adjoint (f h g : Symmetric) :
    starForm (f * h) g = starForm h (starPerp f g) := by
  rw [starForm_apply, map_mul starScale, perp_adjoint]
  rfl

theorem macdonaldPerp_powerSum (k : ℕ+) :
    macdonaldPerp (powerSum RationalFunction k) =
      macdonaldFactor k • perp RationalFunction (powerSum RationalFunction k) := by
  change perp RationalFunction (macdonaldScale (powerSum RationalFunction k)) = _
  rw [macdonaldScale_powerSum, map_smul]

theorem starPerp_powerSum (k : ℕ+) :
    starPerp (powerSum RationalFunction k) =
      starFactor k • perp RationalFunction (powerSum RationalFunction k) := by
  change perp RationalFunction (starScale (powerSum RationalFunction k)) = _
  rw [starScale_powerSum, map_smul]

theorem macdonaldPerp_isHomogeneous {f g : Symmetric} {d e : ℕ}
    (hf : IsHomogeneous f d) (hg : IsHomogeneous g e) :
    IsHomogeneous (macdonaldPerp f g) (e - d) :=
  perp_isHomogeneous RationalFunction (macdonaldScale_isHomogeneous hf) hg

theorem starPerp_isHomogeneous {f g : Symmetric} {d e : ℕ}
    (hf : IsHomogeneous f d) (hg : IsHomogeneous g e) :
    IsHomogeneous (starPerp f g) (e - d) :=
  perp_isHomogeneous RationalFunction (starScale_isHomogeneous hf) hg

theorem macdonaldPerp_eq_zero_of_degree_lt {f g : Symmetric} {d e : ℕ}
    (hf : IsHomogeneous f d) (hg : IsHomogeneous g e) (hed : e < d) : macdonaldPerp f g = 0 :=
  perp_eq_zero_of_degree_lt RationalFunction (macdonaldScale_isHomogeneous hf) hg hed

theorem starPerp_eq_zero_of_degree_lt {f g : Symmetric} {d e : ℕ}
    (hf : IsHomogeneous f d) (hg : IsHomogeneous g e) (hed : e < d) : starPerp f g = 0 :=
  perp_eq_zero_of_degree_lt RationalFunction (starScale_isHomogeneous hf) hg hed

end LeanSF.CoefficientField
