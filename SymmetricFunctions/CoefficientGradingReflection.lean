module

public import SymmetricFunctions.CoefficientBaseChange
public import SymmetricFunctions.Grading

/-! Actual homogeneous grading is preserved by arbitrary coefficient maps and reflected by faithful coefficient maps. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem mapCoefficients_isHomogeneous {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {f : SymmetricFunction R} {n : ℕ} (hf : IsHomogeneous f n) :
    IsHomogeneous (mapCoefficients φ f) n := by
  intro d hd
  apply hf
  intro hz
  apply hd
  change (MvPolynomial.map φ f).coeff d = 0
  rw [MvPolynomial.coeff_map, hz, map_zero]

theorem mapCoefficients_reflects_isHomogeneous {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (hφ : Function.Injective φ) {f : SymmetricFunction R} {n : ℕ}
    (hf : IsHomogeneous (mapCoefficients φ f) n) : IsHomogeneous f n := by
  intro d hd
  apply hf
  change φ (f.coeff d) ≠ 0
  intro hz
  apply hd
  apply hφ
  simpa only [map_zero] using hz

theorem coefficientBaseChange_isHomogeneous_iff (R S : Type*) [CommSemiring R] [CommSemiring S]
    [Algebra R S] (h : Function.Injective (algebraMap R S)) (f : SymmetricFunction R) (n : ℕ) :
    IsHomogeneous (coefficientBaseChange R S f) n ↔ IsHomogeneous f n :=
  ⟨mapCoefficients_reflects_isHomogeneous (algebraMap R S) h,
    mapCoefficients_isHomogeneous (algebraMap R S)⟩

end LeanSF.SymmetricFunction
