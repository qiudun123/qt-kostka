module

public import Papers.QtKostka.TransportEqual

/-!
# Maps of Hecke modules

All module structures use the presented algebra and the same scalar
ring. A generator test for linear maps is deduced from the quotient
of the free algebra, with no spanning assumption on special words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n : ℕ} {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {t : R}

/-- Induct on the scalar, simple generator, product and sum operations. -/
theorem hecke_induction {P : Hecke n t → Prop}
    (scalar : ∀ a, P (algebraMap R _ a))
    (gen : ∀ i, P (generator n t i))
    (mul : ∀ a b, P a → P b → P (a*b))
    (add : ∀ a b, P a → P b → P (a+b)) (a : Hecke n t) : P a := by
  obtain ⟨x,rfl⟩ := RingQuot.mkAlgHom_surjective R (definingPairs n t) a
  induction x using FreeAlgebra.induction R (Fin (n-1)) with
  | grade0 c => rw [AlgHom.commutes]; exact scalar c
  | grade1 i => exact gen i
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

/-- Linear maps respecting the action of every element of the Hecke algebra. -/
def heckeHom (ρ : Hecke n t →ₐ[R] Module.End R V) (σ : Hecke n t →ₐ[R] Module.End R W) :
    Submodule R (V →ₗ[R] W) where
  carrier := {f | ∀ a v, f (ρ a v) = σ a (f v)}
  zero_mem' := by intro a v; simp
  add_mem' := by
    intro f g hf hg a v
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hf a, hg a]
  smul_mem' := by
    intro r f hf a v
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hf a]

variable {ρ : Hecke n t →ₐ[R] Module.End R V} {σ : Hecke n t →ₐ[R] Module.End R W}
    {f : V →ₗ[R] W}

/-- Membership is the full intertwining identity. -/
theorem mem_heckeHom : f ∈ heckeHom ρ σ ↔ ∀ a v, f (ρ a v) = σ a (f v) := Iff.rfl

/-- Simple generators suffice, even over a general commutative ring. -/
theorem mem_heckeHom_iff_generators :
    f ∈ heckeHom ρ σ ↔
      ∀ i v, f (ρ (generator n t i) v) = σ (generator n t i) (f v) := by
  rw [mem_heckeHom]
  refine ⟨fun h i => h _, fun h a => ?_⟩
  induction a using hecke_induction with
  | scalar a =>
    intro v
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, LinearMap.smul_apply,
      Module.End.one_apply, Module.End.one_apply, map_smul]
  | gen i => exact h i
  | mul a b ha hb =>
    intro v
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
    intro v
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

/-- Intertwining commutes with every product, with the first factor on the left. -/
theorem map_oppositeProduct {U : Fin (n-1) → Module.End R V}
    {H : Fin (n-1) → Module.End R W} (h : ∀ i v, f (U i v) = H i (f v))
    (r : List (Fin (n-1))) (v : V) :
    f (oppositeProduct U r v) = oppositeProduct H r (f v) := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [oppositeProduct, oppositeProduct, Module.End.mul_apply, Module.End.mul_apply, h, ih]

end LeanSF.QtKostka
