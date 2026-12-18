module

public import SymmetricFunctions.MacdonaldBaseChange
public import SymmetricFunctions.ParameterCoordinateGenerating

/-! Actual M-alphabet additions and complete-coordinate additions commute with coefficient extension. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

variable (S : Type*) [CommRing S] [Algebra ℚ S] [Algebra RationalFunction S]

noncomputable def addMAlphabetOver : SymmetricFunction S →ₐ[S] Polynomial (SymmetricFunction S) :=
  addScaledAlphabet S (coefficientWeights RationalFunction S denominatorUnit)

noncomputable def parameterCoordinateAddMOver (i : Fin 2) :
    SymmetricFunction S →ₐ[S] Polynomial (SymmetricFunction S) :=
  (Polynomial.mapAlgHom (parameterCoordinatesOver S i).toAlgHom).comp
    ((addMAlphabetOver S).comp (parameterCoordinatesOver S i).symm.toAlgHom)

theorem coefficientBaseChange_addMAlphabet (f : Symmetric) :
    Polynomial.mapAlgHom (coefficientBaseChange RationalFunction S) (addMAlphabet f) =
      addMAlphabetOver S (coefficientBaseChange RationalFunction S f) :=
  coefficientBaseChange_addScaledAlphabet RationalFunction S denominatorUnit f

theorem coefficientBaseChange_parameterCoordinateAddM (i : Fin 2) (f : Symmetric) :
    Polynomial.mapAlgHom (coefficientBaseChange RationalFunction S) (parameterCoordinateAddM i f) =
      parameterCoordinateAddMOver S i (coefficientBaseChange RationalFunction S f) := by
  apply Polynomial.ext
  intro n
  simp only [Polynomial.coeff_mapAlgHom_apply, parameterCoordinateAddM, parameterCoordinateAddMOver,
    AlgHom.comp_apply, Polynomial.coeff_mapAlgHom_apply, AlgEquiv.coe_toAlgHom]
  rw [coefficientBaseChange_parameterCoordinates]
  have h := congrArg (fun P => P.coeff n)
    (coefficientBaseChange_addMAlphabet S ((parameterCompleteCoordinates i).symm f))
  rw [Polynomial.coeff_mapAlgHom_apply, coefficientBaseChange_parameterCoordinates_symm] at h
  rw [h]

end LeanSF.CoefficientField
