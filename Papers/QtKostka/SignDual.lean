module

public import Papers.QtKostka.SortingElement
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dual of the quotient by the internal sign relations

An adjointness relation converts each of the annihilation conditions
into an eigenvector equation. The construction gives an actual linear
equivalence and records how it evaluates on quotient classes.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Module

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {n l : ℕ} {t : K} {U : Fin (n-1) → Module.End K V} {H : Fin (n-1) → Module.End K W}

/-- The adjoint of Uᵢ+1 is the operator t-Hᵢ. -/
def SignAdjoint (e : W ≃ₗ[K] Dual K V) (t : K)
    (U : Fin (n-1) → Module.End K V) (H : Fin (n-1) → Module.End K W) : Prop :=
  ∀ i w v, e w (U i v + v) = e (t • w - H i w) v

variable {e : W ≃ₗ[K] Dual K V}

/-- Annihilating the internal relations is equivalent to being fixed on each block. -/
theorem signRelations_le_ker_iff (h : SignAdjoint e t U H) (β : Fin l → ℕ) (w : W) :
    signRelations β U ≤ LinearMap.ker (e w) ↔ BlockFixed β t H w := by
  rw [signRelations_le]
  constructor
  · intro hv i hi
    apply Eq.symm
    apply sub_eq_zero.mp
    apply e.injective
    rw [map_zero]
    ext v
    rw [← h]
    exact LinearMap.mem_ker.mp (hv i hi v)
  · intro hw i hi v
    rw [LinearMap.mem_ker, h, hw i hi, sub_self, map_zero]
    rfl

/-- Restriction of the pairing to sign classes and fixed vectors. -/
noncomputable def signDualMap (h : SignAdjoint e t U H) (β : Fin l → ℕ) :
    fixedSpace β t H →ₗ[K] Dual K (SignQuotient β U) where
  toFun w := (signRelations β U).liftQ (e w.val)
    ((signRelations_le_ker_iff h β _).mpr (mem_fixedSpace.mp w.property))
  map_add' w u := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := (signRelations β U).mkQ_surjective v
    change e (w.val + u.val) x = e w.val x + e u.val x
    rw [map_add, LinearMap.add_apply]
  map_smul' a w := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := (signRelations β U).mkQ_surjective v
    change e (a • w.val) x = a • e w.val x
    rw [map_smul, LinearMap.smul_apply]

/-- Pullback along the quotient projection is the original perfect pairing. -/
theorem signDualMap_pull (h : SignAdjoint e t U H) (β : Fin l → ℕ) (w : fixedSpace β t H) :
    (signRelations β U).mkQ.dualMap (signDualMap h β w) = e w.val := rfl

/-- Every functional on the sign quotient comes from one and only one fixed vector. -/
theorem signDualMap_bijective (h : SignAdjoint e t U H) (β : Fin l → ℕ) :
    Function.Bijective (signDualMap h β) := by
  constructor
  · intro w u he
    apply Subtype.ext
    apply e.injective
    rw [← signDualMap_pull h β w, ← signDualMap_pull h β u, he]
  · intro φ
    obtain ⟨w, hw⟩ := e.surjective ((signRelations β U).mkQ.dualMap φ)
    have hf : w ∈ fixedSpace β t H := by
      rw [mem_fixedSpace, ← signRelations_le_ker_iff h β, hw]
      intro v hv
      rw [LinearMap.mem_ker, LinearMap.dualMap_apply]
      have hz : (signRelations β U).mkQ v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
      rw [hz, map_zero]
    refine ⟨⟨w, hf⟩, LinearMap.dualMap_injective_of_surjective (signRelations β U).mkQ_surjective ?_⟩
    rw [signDualMap_pull]
    exact hw

/-- The dual of the quotient is canonically identified with the required fixed space. -/
noncomputable def signDualEquiv (h : SignAdjoint e t U H) (β : Fin l → ℕ) :
    fixedSpace β t H ≃ₗ[K] Dual K (SignQuotient β U) :=
  LinearEquiv.ofBijective _ (signDualMap_bijective h β)

/-- The canonical isomorphism evaluated on a quotient representative. -/
theorem signDualEquiv_apply (h : SignAdjoint e t U H) (β : Fin l → ℕ)
    (w : fixedSpace β t H) (v : V) :
    signDualEquiv h β w ((signRelations β U).mkQ v) = e w.val v := rfl

end LeanSF.QtKostka
