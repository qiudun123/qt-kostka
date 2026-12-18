module

public import SymmetricFunctions.PowerScalePerp
public import SymmetricFunctions.AddOneAlphabet
public import SymmetricFunctions.PerpGrading

/-! Adding an auxiliary alphabet with arbitrary unit power weights over a Q-algebra. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def addScaledAlphabet (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) : SymmetricFunction R →ₐ[R] Polynomial (SymmetricFunction R) :=
  (Polynomial.mapAlgHom (powerScaleEquiv R a).symm.toAlgHom).comp
    ((addOneAlphabet R).comp (powerScaleEquiv R a).toAlgHom)

theorem addScaledAlphabet_apply (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (f : SymmetricFunction R) :
    addScaledAlphabet R a f = Polynomial.mapAlgHom (powerScaleEquiv R a).symm.toAlgHom
      (addOneAlphabet R (powerScaleEquiv R a f)) := rfl

theorem coeff_addScaledAlphabet (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (f : SymmetricFunction R) (r : ℕ) :
    (addScaledAlphabet R a f).coeff r = perp R (powerScaleEquiv R a (complete R r)) f := by
  rw [addScaledAlphabet_apply, Polynomial.coeff_mapAlgHom_apply,
    ← perp_complete_eq_addOneCoefficient]
  exact (powerScaleEquiv_perp R a (complete R r) f).symm

@[simp] theorem addScaledAlphabet_powerSum (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (k : ℕ+) :
    addScaledAlphabet R a (powerSum R k) = Polynomial.C (powerSum R k) +
      (a k : R) • (Polynomial.X ^ (k : ℕ) : Polynomial (SymmetricFunction R)) := by
  rw [addScaledAlphabet_apply, powerScaleEquiv_powerSum, map_smul,
    addOneAlphabet_powerSum, map_smul]
  simp only [map_add, Polynomial.coe_mapAlgHom, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, smul_add]
  congr 1
  change (a k : R) • Polynomial.C ((powerScaleEquiv R a).symm (powerSum R k)) = _
  rw [Polynomial.smul_C, powerScaleEquiv_symm_powerSum, smul_smul, Units.mul_inv, one_smul]

@[simp] theorem addScaledAlphabet_C (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (r : R) :
    addScaledAlphabet R a (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) :=
  (addScaledAlphabet R a).commutes r

theorem coeff_addScaledAlphabet_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) {f : SymmetricFunction R} {n : ℕ} (hf : IsHomogeneous f n) (r : ℕ) :
    IsHomogeneous ((addScaledAlphabet R a f).coeff r) (n - r) := by
  rw [coeff_addScaledAlphabet]
  exact perp_isHomogeneous R
    (powerScaleEquiv_isHomogeneous R a (complete_isHomogeneous R r)) hf

theorem coeff_addScaledAlphabet_eq_zero_of_degree_lt (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) {f : SymmetricFunction R} {n : ℕ} (hf : IsHomogeneous f n)
    (r : ℕ) (hnr : n < r) : (addScaledAlphabet R a f).coeff r = 0 := by
  rw [coeff_addScaledAlphabet]
  exact perp_eq_zero_of_degree_lt R
    (powerScaleEquiv_isHomogeneous R a (complete_isHomogeneous R r)) hf hnr

end LeanSF.SymmetricFunction
