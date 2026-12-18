module

public import SymmetricFunctions.ParameterComplete
public import SymmetricFunctions.OneAlphabetBaseChange
public import SymmetricFunctions.GeometricCompleteClearing
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Original q/t divided-complete one-letter values equal the genuine geometric q-product formula. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem oneAlphabet_inverseOneMinusParameter (i : Fin 2) (f : Symmetric) :
    oneAlphabet RationalFunction (inverseOneMinusParameter i f) =
      geometricAlphabet RationalFunction (parameter i) f := by
  with_unfolding_all
    have h : (oneAlphabet RationalFunction).comp (inverseOneMinusParameter i).toAlgHom =
        geometricAlphabet RationalFunction (parameter i) := by
      apply power_algHom_ext
      intro j
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, inverseOneMinusParameter_powerSum,
        map_smul, oneAlphabet_powerSum, smul_eq_mul, mul_one, geometricAlphabet_powerSum]
    exact DFunLike.congr_fun h f

theorem oneAlphabet_parameterComplete (i : Fin 2) (n : ℕ) :
    oneAlphabet RationalFunction (parameterComplete i n) =
      (geometricCompleteDenominator RationalFunction (parameter i) n)⁻¹ := by
  with_unfolding_all
    rw [parameterComplete, oneAlphabet_inverseOneMinusParameter,
      geometricAlphabet_complete RationalFunction (parameter i)
        (fun j => one_sub_parameter_pow_ne_zero i j j.property)]
    rfl

theorem oneAlphabet_parameterComplete_ne_zero (i : Fin 2) (n : ℕ) :
    oneAlphabet RationalFunction (parameterComplete i n) ≠ 0 := by
  with_unfolding_all
    rw [oneAlphabet_parameterComplete]
    exact inv_ne_zero (geometricCompleteDenominator_ne_zero RationalFunction (parameter i)
      (fun j => one_sub_parameter_pow_ne_zero i j j.property) n)

end LeanSF.CoefficientField
