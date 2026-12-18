module

public import SymmetricFunctions.MacdonaldPlethysm
public import SymmetricFunctions.AddScaledAlphabet

/-! Actual (1-q) and (1-t) alphabet automorphisms, their inverses and decompositions. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def oneMinusParameterUnit (i : Fin 2) (k : ℕ+) : RationalFunctionˣ :=
  Units.mk0 (1 - parameter i ^ (k : ℕ)) (one_sub_parameter_pow_ne_zero i k k.property)

noncomputable def oneMinusParameter (i : Fin 2) : Symmetric ≃ₐ[RationalFunction] Symmetric :=
  powerScaleEquiv RationalFunction (oneMinusParameterUnit i)

noncomputable def inverseOneMinusParameter (i : Fin 2) : Symmetric ≃ₐ[RationalFunction] Symmetric :=
  (oneMinusParameter i).symm

@[simp] theorem oneMinusParameter_powerSum (i : Fin 2) (k : ℕ+) :
    oneMinusParameter i (powerSum RationalFunction k) =
      (1 - parameter i ^ (k : ℕ)) • powerSum RationalFunction k :=
  powerScaleEquiv_powerSum RationalFunction (oneMinusParameterUnit i) k

@[simp] theorem inverseOneMinusParameter_powerSum (i : Fin 2) (k : ℕ+) :
    inverseOneMinusParameter i (powerSum RationalFunction k) =
      (1 - parameter i ^ (k : ℕ))⁻¹ • powerSum RationalFunction k := by
  simp only [inverseOneMinusParameter, oneMinusParameter, powerScaleEquiv_symm_powerSum,
    oneMinusParameterUnit, Units.val_inv_eq_inv_val, Units.val_mk0]

theorem plethysmRight_oneMinusParameter (i : Fin 2) :
    plethysmRight ((1 - parameter i) • powerSum RationalFunction 1) = (oneMinusParameter i).toAlgHom := by
  rw [plethysmRight_scalar_powerSum_one]
  apply power_algHom_ext
  intro k
  change powerScale RationalFunction (fun n => adams n (1 - parameter i))
    (powerSum RationalFunction k) = oneMinusParameter i (powerSum RationalFunction k)
  simp only [powerScale_powerSum, map_sub, map_one, adams_parameter, oneMinusParameter_powerSum]

theorem plethysmRight_inverseOneMinusParameter (i : Fin 2) :
    plethysmRight ((1 - parameter i)⁻¹ • powerSum RationalFunction 1) =
      (inverseOneMinusParameter i).toAlgHom := by
  rw [plethysmRight_scalar_powerSum_one]
  apply power_algHom_ext
  intro k
  change powerScale RationalFunction (fun n => adams n (1 - parameter i)⁻¹)
    (powerSum RationalFunction k) = inverseOneMinusParameter i (powerSum RationalFunction k)
  simp only [powerScale_powerSum, map_inv₀, map_sub, map_one, adams_parameter,
    inverseOneMinusParameter_powerSum]

theorem oneMinusParameter_isHomogeneous (i : Fin 2) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) : IsHomogeneous (oneMinusParameter i f) n :=
  powerScaleEquiv_isHomogeneous RationalFunction (oneMinusParameterUnit i) hf

theorem inverseOneMinusParameter_isHomogeneous (i : Fin 2) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) : IsHomogeneous (inverseOneMinusParameter i f) n :=
  powerScaleEquiv_symm_isHomogeneous RationalFunction (oneMinusParameterUnit i) hf

theorem multiplyM_eq_oneMinusParameters (f : Symmetric) :
    multiplyM f = oneMinusParameter 0 (oneMinusParameter 1 f) := by
  have he : multiplyM.toAlgHom = (oneMinusParameter 0).toAlgHom.comp (oneMinusParameter 1).toAlgHom := by
    apply power_algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, multiplyM_powerSum,
      oneMinusParameter_powerSum, map_smul, smul_smul]
    congr 1
    unfold plethysticDenominator q t
    ring
  exact DFunLike.congr_fun he f

theorem macdonaldScale_eq_oneMinusParameters (f : Symmetric) :
    macdonaldScale f = inverseOneMinusParameter 1 (oneMinusParameter 0 f) := by
  have he : macdonaldScale.toAlgHom =
      (inverseOneMinusParameter 1).toAlgHom.comp (oneMinusParameter 0).toAlgHom := by
    apply power_algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, macdonaldScale_powerSum,
      oneMinusParameter_powerSum, map_smul, inverseOneMinusParameter_powerSum, smul_smul]
    congr 1
  exact DFunLike.congr_fun he f

end LeanSF.CoefficientField
