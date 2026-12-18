module

public import SymmetricFunctions.PowerEvaluationInto
public import SymmetricFunctions.CompletePowerDerivative
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Coeff

/-! Adding an actual auxiliary letter z, with p_k[X+z]=p_k[X]+z^k. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

@[simp] theorem powerSumAlgEquiv_C (R : Type*) [CommRing R] [Algebra ℚ R] (r : R) :
    powerSumAlgEquiv R (MvPolynomial.C r) = MvPolynomial.C r := (powerSumAlgEquiv R).commutes r

noncomputable def addOneAlphabet (R : Type*) [CommRing R] [Algebra ℚ R] :
    SymmetricFunction R →ₐ[R] Polynomial (SymmetricFunction R) :=
  powerEvaluationInto R (Polynomial (SymmetricFunction R))
    (fun k => Polynomial.C (powerSum R k) + Polynomial.X ^ (k : ℕ))

@[simp] theorem addOneAlphabet_powerSum (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ+) :
    addOneAlphabet R (powerSum R k) = Polynomial.C (powerSum R k) + Polynomial.X ^ (k : ℕ) :=
  powerEvaluationInto_powerSum R _ _ k

theorem addOneAlphabet_powerSumAux_succ (R : Type*) [CommRing R] [Algebra ℚ R] (i : ℕ) :
    addOneAlphabet R (powerSumAux R (i + 1)) =
      Polynomial.C (powerSumAux R (i + 1)) + Polynomial.X ^ (i + 1) := by
  have h := addOneAlphabet_powerSum R ⟨i + 1, Nat.succ_pos i⟩
  exact h

@[simp] theorem addOneAlphabet_C (R : Type*) [CommRing R] [Algebra ℚ R] (r : R) :
    addOneAlphabet R (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) :=
  (addOneAlphabet R).commutes r

noncomputable def addOneCoefficient (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    SymmetricFunction R →ₗ[R] SymmetricFunction R :=
  ((Polynomial.lcoeff (SymmetricFunction R) r).restrictScalars R).comp (addOneAlphabet R).toLinearMap

theorem addOneCoefficient_apply (R : Type*) [CommRing R] [Algebra ℚ R]
    (r : ℕ) (f : SymmetricFunction R) : addOneCoefficient R r f = (addOneAlphabet R f).coeff r := rfl

theorem perp_complete_eq_addOneCoefficient (R : Type*) [CommRing R] [Algebra ℚ R]
    (r : ℕ) (f : SymmetricFunction R) :
    perp R (complete R r) f = (addOneAlphabet R f).coeff r := by
  obtain ⟨p, rfl⟩ := (powerSumAlgEquiv R).surjective f
  induction p using MvPolynomial.induction_on generalizing r with
  | C c => rw [powerSumAlgEquiv_C, perp_complete_C, addOneAlphabet_C, Polynomial.coeff_C]
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, powerSumAlgEquiv_X, mul_comm (powerSumAlgEquiv R p),
      perp_complete_mul_powerSumAux, map_mul, addOneAlphabet_powerSumAux_succ,
      add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', hp r]
    by_cases hi : i + 1 ≤ r
    · rw [ite_eq_left hi, ite_eq_left hi, hp (r - (i + 1))]
    · rw [ite_eq_right hi, ite_eq_right hi]

theorem perp_complete_eq_addOneCoefficient_map (R : Type*) [CommRing R] [Algebra ℚ R] (r : ℕ) :
    perp R (complete R r) = addOneCoefficient R r := by
  apply LinearMap.ext
  intro f
  exact perp_complete_eq_addOneCoefficient R r f

end LeanSF.SymmetricFunction
