module

public import SymmetricFunctions.Omega
public import SymmetricFunctions.PartitionProducts

/-! The partition-indexed complete basis over every commutative ring. -/

@[expose] public section

open Module

namespace LeanSF.SymmetricFunction

noncomputable def completeProduct (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    SymmetricFunction R := (μ.parts.map (complete R)).prod

theorem omega_elementaryProduct (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    omega R (elementaryProduct R μ) = completeProduct R μ := by
  rw [elementaryProduct, map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro k _
  exact omega_elementary R k

theorem omega_completeProduct (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    omega R (completeProduct R μ) = elementaryProduct R μ := by
  rw [completeProduct, map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro k _
  exact omega_complete R k

noncomputable def homogeneousOmega (R : Type*) [CommRing R] (n : ℕ) :
    homogeneousSubmodule R n ≃ₗ[R] homogeneousSubmodule R n where
  toFun f := ⟨omega R f.val, omega_isHomogeneous R f.property⟩
  invFun f := ⟨omega R f.val, omega_isHomogeneous R f.property⟩
  left_inv f := Subtype.ext (omega_apply_apply R f.val)
  right_inv f := Subtype.ext (omega_apply_apply R f.val)
  map_add' f g := Subtype.ext (map_add (omega R) f.val g.val)
  map_smul' r f := Subtype.ext (map_smul (omega R) r f.val)

noncomputable def completeBasis (R : Type*) [CommRing R] (n : ℕ) :
    Basis (Nat.Partition n) R (homogeneousSubmodule R n) :=
  (elementaryBasis R n).map (homogeneousOmega R n)

theorem completeBasis_eq_product (R : Type*) [CommRing R] (n : ℕ) (μ : Nat.Partition n) :
    (completeBasis R n μ).val = completeProduct R μ := by
  simp only [completeBasis, Basis.map_apply]
  change omega R (elementaryBasis R n μ).val = _
  rw [elementaryBasis_eq_product, omega_elementaryProduct]

theorem completeProduct_isHomogeneous (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    IsHomogeneous (completeProduct R μ) n := by
  rw [← omega_elementaryProduct]
  exact omega_isHomogeneous R (elementaryProduct_isHomogeneous R μ)

theorem specialize_completeProduct (R : Type*) [CommRing R] (m : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    (specialize R m (completeProduct R μ)).val = MvPolynomial.hsymmPart (Fin m) R μ := by
  let f : SymmetricFunction R →ₐ[R] MvPolynomial (Fin m) R :=
    (MvPolynomial.symmetricSubalgebra (Fin m) R).val.comp (specialize R m)
  change f (completeProduct R μ) = _
  rw [completeProduct, map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro k _
  exact specialize_complete R m k

end LeanSF.SymmetricFunction
