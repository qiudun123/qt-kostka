module

public import SymmetricFunctions.CoefficientField
public import SymmetricFunctions.PowerScale

/-!
# Proved plethystic alphabet substitutions over Q(q,t)

`multiplyM`, `divideM` and `qMinusOne` are actual algebra automorphisms of the
stable symmetric-function ring. Their action on every positive power sum is
proved. This module does not yet implement general two-argument plethysm.
-/

@[expose] public section

namespace LeanSF.CoefficientField

abbrev Symmetric := SymmetricFunction RationalFunction

noncomputable def denominatorUnit (k : ℕ+) : RationalFunctionˣ :=
  Units.mk0 (plethysticDenominator k) (plethysticDenominator_ne_zero k)

/-- F[X] ↦ F[MX], where p_n[M]=(1-q^n)(1-t^n). -/
noncomputable def multiplyM : Symmetric ≃ₐ[RationalFunction] Symmetric :=
  SymmetricFunction.powerScaleEquiv RationalFunction denominatorUnit

/-- F[X] ↦ F[X/M], with a proved inverse F[X] ↦ F[MX]. -/
noncomputable def divideM : Symmetric ≃ₐ[RationalFunction] Symmetric := multiplyM.symm

@[simp] theorem multiplyM_powerSum (k : ℕ+) :
    multiplyM (SymmetricFunction.powerSum RationalFunction k) =
      plethysticDenominator k • SymmetricFunction.powerSum RationalFunction k := by
  simp only [multiplyM, SymmetricFunction.powerScaleEquiv_powerSum, denominatorUnit, Units.val_mk0]

@[simp] theorem divideM_powerSum (k : ℕ+) :
    divideM (SymmetricFunction.powerSum RationalFunction k) =
      (plethysticDenominator k)⁻¹ • SymmetricFunction.powerSum RationalFunction k := by
  simp only [divideM, multiplyM, SymmetricFunction.powerScaleEquiv_symm_powerSum,
    denominatorUnit, Units.val_inv_eq_inv_val, Units.val_mk0]

@[simp] theorem divideM_multiplyM (f : Symmetric) : divideM (multiplyM f) = f :=
  multiplyM.symm_apply_apply f

@[simp] theorem multiplyM_divideM (f : Symmetric) : multiplyM (divideM f) = f :=
  multiplyM.apply_symm_apply f

noncomputable def qMinusOneUnit (k : ℕ+) : RationalFunctionˣ :=
  Units.mk0 (q ^ (k : ℕ) - 1) (sub_ne_zero.mpr (q_pow_ne_one k k.property))

/-- F[X] ↦ F[(q-1)X], with injectivity proved from concrete coefficient units. -/
noncomputable def qMinusOne : Symmetric ≃ₐ[RationalFunction] Symmetric :=
  SymmetricFunction.powerScaleEquiv RationalFunction qMinusOneUnit

@[simp] theorem qMinusOne_powerSum (k : ℕ+) :
    qMinusOne (SymmetricFunction.powerSum RationalFunction k) =
      (q ^ (k : ℕ) - 1) • SymmetricFunction.powerSum RationalFunction k := by
  simp only [qMinusOne, SymmetricFunction.powerScaleEquiv_powerSum, qMinusOneUnit, Units.val_mk0]

theorem qMinusOne_injective : Function.Injective qMinusOne := qMinusOne.injective

theorem eq_iff_qMinusOne_eq (f g : Symmetric) : f = g ↔ qMinusOne f = qMinusOne g :=
  ⟨congrArg qMinusOne, fun h => qMinusOne.injective h⟩

end LeanSF.CoefficientField
