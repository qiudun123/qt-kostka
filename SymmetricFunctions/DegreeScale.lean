module

public import SymmetricFunctions.WeightedVariableScale
public import SymmetricFunctions.GradedCoordinates

/-! Multiplication of every actual alphabet letter by a scalar, with its exact graded action. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def degreeScale (R : Type*) [CommRing R] (b : R) :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (b ^ (i + 1)) * MvPolynomial.X i)

theorem degreeScale_of_isHomogeneous (R : Type*) [CommRing R] (b : R)
    {f : SymmetricFunction R} {n : ℕ} (hf : IsHomogeneous f n) : degreeScale R b f = b ^ n • f := by
  change MvPolynomial.aeval _ f = _
  rw [aeval_weighted_scale hf, Algebra.smul_def, MvPolynomial.algebraMap_eq]

@[simp] theorem degreeScale_complete (R : Type*) [CommRing R] (b : R) (n : ℕ) :
    degreeScale R b (complete R n) = b ^ n • complete R n :=
  degreeScale_of_isHomogeneous R b (complete_isHomogeneous R n)

@[simp] theorem degreeScale_elementary (R : Type*) [CommRing R] (b : R) (n : ℕ) :
    degreeScale R b (elementary R n) = b ^ n • elementary R n :=
  degreeScale_of_isHomogeneous R b (elementary_isHomogeneous R n)

@[simp] theorem degreeScale_powerSum (R : Type*) [CommRing R] (b : R) (j : ℕ+) :
    degreeScale R b (powerSum R j) = b ^ (j : ℕ) • powerSum R j :=
  degreeScale_of_isHomogeneous R b (powerSum_isHomogeneous R j)

theorem degreeScale_eq_powerScale (R : Type*) [CommRing R] [Algebra ℚ R] (b : R) :
    degreeScale R b = powerScale R (fun j => b ^ (j : ℕ)) := by
  apply power_algHom_ext
  intro j
  rw [degreeScale_powerSum, powerScale_powerSum]

end LeanSF.SymmetricFunction
