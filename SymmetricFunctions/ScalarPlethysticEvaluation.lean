module

public import SymmetricFunctions.PowerEvaluationInto
public import SymmetricFunctions.Plethysm
public import SymmetricFunctions.PlethysticAlphabet
public import SymmetricFunctions.ZeroAlphabet
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Actual scalar alphabets use the coefficient Adams operations, including virtual subtraction. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

@[expose] noncomputable def scalarAlphabet (a : RationalFunction) :
    Symmetric →ₐ[RationalFunction] RationalFunction :=
  powerEvaluationInto RationalFunction RationalFunction (fun n => adams n a)

@[simp] theorem scalarAlphabet_powerSum (a : RationalFunction) (n : ℕ+) :
    scalarAlphabet a (powerSum RationalFunction n) = adams n a :=
  powerEvaluationInto_powerSum RationalFunction RationalFunction _ n

theorem plethysm_scalarAlphabet (a : RationalFunction) (f : Symmetric) :
    plethysm f (MvPolynomial.C a) = MvPolynomial.C (scalarAlphabet a f) := by
  with_unfolding_all
    have h : plethysmRight (MvPolynomial.C a) =
        (Algebra.ofId RationalFunction Symmetric).comp (scalarAlphabet a) := by
      apply power_algHom_ext
      intro n
      change plethysm (powerSum RationalFunction n) (MvPolynomial.C a) =
        MvPolynomial.C (scalarAlphabet a (powerSum RationalFunction n))
      rw [plethysm_powerSum, symmetricAdams_C, scalarAlphabet_powerSum]
    exact DFunLike.congr_fun h f

@[simp] theorem scalarAlphabet_zero : scalarAlphabet 0 = zeroAlphabet RationalFunction := by
  with_unfolding_all
    apply power_algHom_ext
    intro n
    rw [scalarAlphabet_powerSum, map_zero,
      zeroAlphabet_of_isHomogeneous_pos RationalFunction
        (powerSum_isHomogeneous RationalFunction n) n.property]

@[simp] theorem scalarAlphabet_neg_one_powerSum (n : ℕ+) :
    scalarAlphabet (-1) (powerSum RationalFunction n) = -1 := by
  rw [scalarAlphabet_powerSum, map_neg, map_one]

end LeanSF.CoefficientField
