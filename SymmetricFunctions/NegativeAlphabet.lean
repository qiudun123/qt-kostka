module

public import SymmetricFunctions.OmegaPowerSum
public import SymmetricFunctions.WeightedVariableScale

/-! Integral virtual-alphabet negation: f[-X]=(-1)^degree omega(f) on homogeneous f. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def negativeAlphabet (R : Type*) [CommRing R] :
    SymmetricFunction R →ₐ[R] SymmetricFunction R := (degreeSign R).comp (omega R).toAlgHom

theorem negativeAlphabet_of_isHomogeneous (R : Type*) [CommRing R]
    {f : SymmetricFunction R} {d : ℕ} (hf : IsHomogeneous f d) :
    negativeAlphabet R f = (-1 : R) ^ d • omega R f := by
  change degreeSign R (omega R f) = _
  exact degreeSign_of_isHomogeneous R (omega_isHomogeneous R hf)

theorem negativeAlphabet_elementary (R : Type*) [CommRing R] (n : ℕ) :
    negativeAlphabet R (elementary R n) = (-1 : R) ^ n • complete R n := by
  rw [negativeAlphabet_of_isHomogeneous R (elementary_isHomogeneous R n), omega_elementary]

theorem negativeAlphabet_complete (R : Type*) [CommRing R] (n : ℕ) :
    negativeAlphabet R (complete R n) = (-1 : R) ^ n • elementary R n := by
  rw [negativeAlphabet_of_isHomogeneous R (complete_isHomogeneous R n), omega_complete]

theorem negativeAlphabet_powerSum (R : Type*) [CommRing R] (n : ℕ+) :
    negativeAlphabet R (powerSum R n) = (-1 : R) • powerSum R n := by
  rw [negativeAlphabet_of_isHomogeneous R (powerSum_isHomogeneous R n), omega_powerSum, smul_smul]
  have hn : (n : ℕ) = (n : ℕ) - 1 + 1 := (Nat.sub_add_cancel n.property).symm
  have hp : (-1 : R) ^ (n : ℕ) = (-1) ^ ((n : ℕ) - 1) * (-1) := by
    calc
      (-1 : R) ^ (n : ℕ) = (-1) ^ ((n : ℕ) - 1 + 1) := congrArg ((-1 : R) ^ ·) hn
      _ = _ := pow_succ _ _
  have hs : (-1 : R) ^ ((n : ℕ) - 1) * (-1) ^ ((n : ℕ) - 1) = 1 := by
    rw [← mul_pow]
    simp only [neg_mul_neg, one_mul, one_pow]
  have hm : (-1 : R) ^ (n : ℕ) * (-1) ^ ((n : ℕ) - 1) = -1 := by
    rw [hp]
    calc
      (-1 : R) ^ ((n : ℕ) - 1) * (-1) * (-1) ^ ((n : ℕ) - 1) =
          ((-1) ^ ((n : ℕ) - 1) * (-1) ^ ((n : ℕ) - 1)) * (-1) := by ring
      _ = -1 := by rw [hs, one_mul]
  rw [hm]

theorem negativeAlphabet_comp_self (R : Type*) [CommRing R] :
    (negativeAlphabet R).comp (negativeAlphabet R) = AlgHom.id R (SymmetricFunction R) := by
  ext i : 1
  change negativeAlphabet R (negativeAlphabet R (elementary R (i + 1))) = elementary R (i + 1)
  rw [negativeAlphabet_elementary, map_smul, negativeAlphabet_complete, smul_smul]
  have h : (-1 : R) ^ (i + 1) * (-1) ^ (i + 1) = 1 := by
    rw [← mul_pow]
    simp only [neg_mul_neg, one_mul, one_pow]
  rw [h, one_smul]

noncomputable def negativeAlphabetEquiv (R : Type*) [CommRing R] :
    SymmetricFunction R ≃ₐ[R] SymmetricFunction R :=
  AlgEquiv.ofAlgHom (negativeAlphabet R) (negativeAlphabet R)
    (negativeAlphabet_comp_self R) (negativeAlphabet_comp_self R)

theorem negativeAlphabet_eq_powerScale (R : Type*) [CommRing R] [Algebra ℚ R] :
    negativeAlphabet R = powerScale R (fun _ => -1) := by
  apply power_algHom_ext
  intro n
  rw [negativeAlphabet_powerSum, powerScale_powerSum]

end LeanSF.SymmetricFunction
