module

public import SymmetricFunctions.HomogeneousPowerScale
public import SymmetricFunctions.CompleteBasis

/-! Actual inverse-scaled complete partition bases over every commutative Q-algebra. -/

@[expose] public section

open Module

namespace LeanSF.SymmetricFunction

noncomputable def inverseScaledCompleteProduct (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) {n : ℕ} (μ : Nat.Partition n) : SymmetricFunction R :=
  (powerScaleEquiv R a).symm (completeProduct R μ)

noncomputable def inverseScaledCompleteBasis (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (n : ℕ) : Basis (Nat.Partition n) R (homogeneousSubmodule R n) :=
  (completeBasis R n).map (homogeneousPowerScaleEquiv R a n).symm

theorem inverseScaledCompleteBasis_eq_product (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (n : ℕ) (μ : Nat.Partition n) :
    (inverseScaledCompleteBasis R a n μ).val = inverseScaledCompleteProduct R a μ := by
  simp only [inverseScaledCompleteBasis, Basis.map_apply]
  change (powerScaleEquiv R a).symm (completeBasis R n μ).val = _
  rw [completeBasis_eq_product]
  rfl

theorem inverseScaledCompleteProduct_eq_multiset (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) {n : ℕ} (μ : Nat.Partition n) :
    inverseScaledCompleteProduct R a μ = (μ.parts.map (fun r => (powerScaleEquiv R a).symm (complete R r))).prod := by
  rw [inverseScaledCompleteProduct, completeProduct, map_multiset_prod, Multiset.map_map]
  rfl

theorem inverseScaledCompleteProduct_isHomogeneous (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) {n : ℕ} (μ : Nat.Partition n) : IsHomogeneous (inverseScaledCompleteProduct R a μ) n :=
  powerScaleEquiv_symm_isHomogeneous R a (completeProduct_isHomogeneous R μ)

theorem inverseScaledCompleteBasis_repr (R : Type*) [CommRing R] [Algebra ℚ R]
    (a : ℕ+ → Rˣ) (n : ℕ) (f : homogeneousSubmodule R n) :
    (inverseScaledCompleteBasis R a n).repr f =
      (completeBasis R n).repr (homogeneousPowerScaleEquiv R a n f) := rfl

end LeanSF.SymmetricFunction
