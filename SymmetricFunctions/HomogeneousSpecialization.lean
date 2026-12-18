module

public import SymmetricFunctions.GradedProjection
public import SymmetricFunctions.PartitionBasis

/-! Actual finite symmetric homogeneous polynomials are exactly the stable component once N >= n. -/

@[expose] public section

namespace LeanSF

noncomputable abbrev finiteHomogeneousSubmodule (R : Type*) [CommSemiring R] (m n : ℕ) :
    Submodule R (FiniteSymmetricPolynomial R m) :=
  (MvPolynomial.homogeneousSubmodule (Fin m) R n).comap
    (MvPolynomial.symmetricSubalgebra (Fin m) R).val.toLinearMap

namespace SymmetricFunction

noncomputable def homogeneousSpecialize (R : Type*) [CommSemiring R] (m n : ℕ) :
    homogeneousSubmodule R n →ₗ[R] finiteHomogeneousSubmodule R m n where
  toFun f := ⟨specialize R m f.val, specialize_isHomogeneous R f.property m⟩
  map_add' f g := Subtype.ext (map_add (specialize R m) f.val g.val)
  map_smul' r f := Subtype.ext (map_smul (specialize R m) r f.val)

theorem homogeneousSpecialize_surjective (R : Type*) [CommRing R] (m n : ℕ) :
    Function.Surjective (homogeneousSpecialize R m n) := by
  intro f
  obtain ⟨g, hg⟩ := specialize_surjective R m f.val
  refine ⟨⟨homogeneousComponent R n g, homogeneousComponent_isHomogeneous R n g⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change (specialize R m (homogeneousComponent R n g)).val = f.val.val
  rw [specialize_homogeneousComponent, hg]
  exact MvPolynomial.homogeneousComponent_eq_self f.property

theorem homogeneousSpecialize_injective (R : Type*) [CommRing R] {m n : ℕ} (hmn : n ≤ m) :
    Function.Injective (homogeneousSpecialize R m n) := by
  intro f g h
  apply Subtype.ext
  exact eq_of_specialize_of_degree_le R hmn (degree_le_of_isHomogeneous f.property)
    (degree_le_of_isHomogeneous g.property) (congrArg Subtype.val h)

noncomputable def homogeneousSpecializationEquiv (R : Type*) [CommRing R] (m n : ℕ)
    (hmn : n ≤ m) : homogeneousSubmodule R n ≃ₗ[R] finiteHomogeneousSubmodule R m n :=
  LinearEquiv.ofBijective (homogeneousSpecialize R m n)
    ⟨homogeneousSpecialize_injective R hmn, homogeneousSpecialize_surjective R m n⟩

theorem homogeneousSpecializationEquiv_apply (R : Type*) [CommRing R] (m n : ℕ)
    (hmn : n ≤ m) (f : homogeneousSubmodule R n) :
    (homogeneousSpecializationEquiv R m n hmn f).val = specialize R m f.val := rfl

theorem specialize_homogeneousSpecializationEquiv_symm (R : Type*) [CommRing R] (m n : ℕ)
    (hmn : n ≤ m) (f : finiteHomogeneousSubmodule R m n) :
    specialize R m ((homogeneousSpecializationEquiv R m n hmn).symm f).val = f.val :=
  congrArg Subtype.val ((homogeneousSpecializationEquiv R m n hmn).apply_symm_apply f)

end SymmetricFunction
end LeanSF
