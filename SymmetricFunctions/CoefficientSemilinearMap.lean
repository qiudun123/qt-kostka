module

public import SymmetricFunctions.CoefficientGradingReflection
public import SymmetricFunctions.PartitionBasis

/-! Actual coefficient maps as semilinear maps, also on each homogeneous component. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem mapCoefficients_smul {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (r : R) (f : SymmetricFunction R) :
    mapCoefficients φ (r • f) = φ r • mapCoefficients φ f := by
  let : Algebra R S := φ.toAlgebra
  exact coefficientBaseChange_smul R S r f

noncomputable def coefficientSemilinearMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) : SymmetricFunction R →ₛₗ[φ] SymmetricFunction S where
  toFun := mapCoefficients φ
  map_add' := (mapCoefficients φ).map_add
  map_smul' := mapCoefficients_smul φ

@[simp] theorem coefficientSemilinearMap_apply {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : SymmetricFunction R) :
    coefficientSemilinearMap φ f = mapCoefficients φ f := rfl

noncomputable def homogeneousCoefficientMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (n : ℕ) :
    homogeneousSubmodule R n →ₛₗ[φ] homogeneousSubmodule S n where
  toFun f := ⟨mapCoefficients φ f.val, mapCoefficients_isHomogeneous φ f.property⟩
  map_add' f g := Subtype.ext ((mapCoefficients φ).map_add f.val g.val)
  map_smul' r f := Subtype.ext (mapCoefficients_smul φ r f.val)

@[simp] theorem homogeneousCoefficientMap_coe {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (n : ℕ) (f : homogeneousSubmodule R n) :
    (homogeneousCoefficientMap φ n f).val = mapCoefficients φ f.val := rfl

theorem homogeneousCoefficientMap_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (hφ : Function.Injective φ) (n : ℕ) :
    Function.Injective (homogeneousCoefficientMap φ n) := by
  intro f g h
  apply Subtype.ext
  exact MvPolynomial.map_injective φ hφ (congrArg Subtype.val h)

theorem mapCoefficients_homogeneousComponent {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (n : ℕ) (f : SymmetricFunction R) :
    mapCoefficients φ (homogeneousComponent R n f) =
      homogeneousComponent S n (mapCoefficients φ f) := by
  apply MvPolynomial.ext
  intro d
  change (MvPolynomial.map φ (MvPolynomial.weightedHomogeneousComponent Nat.succ n f)).coeff d =
    (MvPolynomial.weightedHomogeneousComponent Nat.succ n (MvPolynomial.map φ f)).coeff d
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_weightedHomogeneousComponent,
    MvPolynomial.coeff_weightedHomogeneousComponent, MvPolynomial.coeff_map]
  split_ifs <;> simp only [map_zero]

theorem homogeneousCoefficientMap_surjective {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (hφ : Function.Surjective φ) (n : ℕ) :
    Function.Surjective (homogeneousCoefficientMap φ n) := by
  intro f
  obtain ⟨g, hg⟩ := MvPolynomial.map_surjective φ hφ f.val
  refine ⟨⟨homogeneousComponent R n g, homogeneousComponent_isHomogeneous R n g⟩, ?_⟩
  apply Subtype.ext
  rw [homogeneousCoefficientMap_coe, mapCoefficients_homogeneousComponent]
  change MvPolynomial.weightedHomogeneousComponent Nat.succ n (MvPolynomial.map φ g) = f.val
  rw [hg]
  exact MvPolynomial.weightedHomogeneousComponent_eq_self f.property

end LeanSF.SymmetricFunction
