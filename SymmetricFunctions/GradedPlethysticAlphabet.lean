module

public import SymmetricFunctions.GradedCoordinates
public import SymmetricFunctions.PlethysticAlphabet

/-! The concrete alphabet automorphisms preserve every homogeneous component. -/

@[expose] public section

namespace LeanSF.CoefficientField

theorem multiplyM_isHomogeneous {f : Symmetric} {d : ℕ}
    (hf : SymmetricFunction.IsHomogeneous f d) :
    SymmetricFunction.IsHomogeneous (multiplyM f) d := by
  exact SymmetricFunction.powerScaleEquiv_isHomogeneous RationalFunction denominatorUnit hf

theorem divideM_isHomogeneous {f : Symmetric} {d : ℕ}
    (hf : SymmetricFunction.IsHomogeneous f d) :
    SymmetricFunction.IsHomogeneous (divideM f) d := by
  exact SymmetricFunction.powerScaleEquiv_symm_isHomogeneous RationalFunction denominatorUnit hf

theorem qMinusOne_isHomogeneous {f : Symmetric} {d : ℕ}
    (hf : SymmetricFunction.IsHomogeneous f d) :
    SymmetricFunction.IsHomogeneous (qMinusOne f) d := by
  exact SymmetricFunction.powerScaleEquiv_isHomogeneous RationalFunction qMinusOneUnit hf

theorem isHomogeneous_multiplyM_iff (f : Symmetric) (d : ℕ) :
    SymmetricFunction.IsHomogeneous (multiplyM f) d ↔ SymmetricFunction.IsHomogeneous f d :=
  SymmetricFunction.isHomogeneous_powerScaleEquiv_iff RationalFunction denominatorUnit f d

theorem isHomogeneous_divideM_iff (f : Symmetric) (d : ℕ) :
    SymmetricFunction.IsHomogeneous (divideM f) d ↔ SymmetricFunction.IsHomogeneous f d := by
  constructor
  · intro hf
    simpa only [multiplyM_divideM] using multiplyM_isHomogeneous hf
  · exact divideM_isHomogeneous

theorem isHomogeneous_qMinusOne_iff (f : Symmetric) (d : ℕ) :
    SymmetricFunction.IsHomogeneous (qMinusOne f) d ↔ SymmetricFunction.IsHomogeneous f d :=
  SymmetricFunction.isHomogeneous_powerScaleEquiv_iff RationalFunction qMinusOneUnit f d

end LeanSF.CoefficientField
