module

public import SymmetricFunctions.AddScaledAlphabet
public import SymmetricFunctions.MacdonaldPerp

/-! Actual addition of the plethystic alphabet Mz and its star-adjoint coefficients. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem omega_multiplyM (f : Symmetric) :
    omega RationalFunction (multiplyM f) = multiplyM (omega RationalFunction f) :=
  omega_powerScaleEquiv RationalFunction denominatorUnit f

theorem starScale_elementary (r : ℕ) :
    starScale (elementary RationalFunction r) = multiplyM (complete RationalFunction r) := by
  rw [starScale_eq_omega_multiplyM, omega_multiplyM, omega_elementary]

noncomputable def addMAlphabet : Symmetric →ₐ[RationalFunction] Polynomial Symmetric :=
  addScaledAlphabet RationalFunction denominatorUnit

theorem addMAlphabet_apply (f : Symmetric) :
    addMAlphabet f = Polynomial.mapAlgHom divideM.toAlgHom (addOneAlphabet RationalFunction (multiplyM f)) := rfl

theorem coeff_addMAlphabet (f : Symmetric) (r : ℕ) :
    (addMAlphabet f).coeff r = starPerp (elementary RationalFunction r) f := by
  rw [addMAlphabet, coeff_addScaledAlphabet]
  rw [starPerp_apply, starScale_elementary]
  rfl

@[simp] theorem addMAlphabet_powerSum (k : ℕ+) :
    addMAlphabet (powerSum RationalFunction k) = Polynomial.C (powerSum RationalFunction k) +
      plethysticDenominator k • (Polynomial.X ^ (k : ℕ) : Polynomial Symmetric) := by
  exact addScaledAlphabet_powerSum RationalFunction denominatorUnit k

@[simp] theorem addMAlphabet_C (r : RationalFunction) :
    addMAlphabet (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) :=
  addMAlphabet.commutes r

theorem coeff_addMAlphabet_eq_zero_of_degree_lt {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) (r : ℕ) (hnr : n < r) : (addMAlphabet f).coeff r = 0 := by
  rw [coeff_addMAlphabet]
  exact starPerp_eq_zero_of_degree_lt (elementary_isHomogeneous RationalFunction r) hf hnr

end LeanSF.CoefficientField
