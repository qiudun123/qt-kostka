module

public import Papers.QtKostka.ParabolicCharacter

/-!
# Evaluation at one in Lemma 4.11

The homomorphisms on the right of Frobenius reciprocity are defined
by intertwining the actions of *all* elements of the subalgebra.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n k : ℕ} {α : Fin k → ℕ} {R V : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] {t : R}

/-- Maps from the trivial one-dimensional module to the restricted representation. -/
def parabolicHom (α : Fin k → ℕ) (ρ : Hecke n t →ₐ[R] Module.End R V) :
    Submodule R (R →ₗ[R] V) where
  carrier := {f | ∀ b ∈ parabolic n α t, ∀ a, f (trivialCharacter n t b * a) = ρ b (f a)}
  zero_mem' := by intro b _ a; simp
  add_mem' := by
    intro f g hf hg b hb a
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hf b hb, hg b hb]
  smul_mem' := by
    intro r f hf b hb a
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hf b hb]

/-- The value at one determines any R-linear map out of the scalar module. -/
theorem scalarMap_apply (f : R →ₗ[R] V) (r : R) : f r = r • f 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

/-- Intertwining the restricted actions is equivalent to the condition on the unit. -/
theorem mem_parabolicHom_iff {ρ : Hecke n t →ₐ[R] Module.End R V} {f : R →ₗ[R] V} :
    f ∈ parabolicHom α ρ ↔ f 1 ∈ moduleInvariants α t ρ := by
  rw [mem_moduleInvariants_iff]
  constructor
  · intro h b hb
    rw [← h b hb 1, mul_one, scalarMap_apply]
  · intro h b hb a
    rw [scalarMap_apply, scalarMap_apply f a, map_smul, h b hb, smul_smul, mul_comm]

/-- The second isomorphism of Lemma 4.11, by evaluation at one. -/
noncomputable def parabolicEvaluation (α : Fin k → ℕ)
    (ρ : Hecke n t →ₐ[R] Module.End R V) :
    parabolicHom α ρ ≃ₗ[R] moduleInvariants α t ρ where
  toFun f := ⟨f.val 1, mem_parabolicHom_iff.mp f.property⟩
  invFun v := ⟨LinearMap.toSpanSingleton R V v.val, mem_parabolicHom_iff.mpr
    (by rw [LinearMap.toSpanSingleton_apply, one_smul]; exact v.property)⟩
  left_inv f := by
    apply Subtype.ext
    exact LinearMap.ext fun a => (scalarMap_apply f.val a).symm
  right_inv v := Subtype.ext (one_smul R v.val)
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- The forward evaluation formula. -/
theorem parabolicEvaluation_apply (ρ : Hecke n t →ₐ[R] Module.End R V)
    (f : parabolicHom α ρ) : (parabolicEvaluation α ρ f).val = f.val 1 := rfl

/-- The inverse sends v to the map sending each scalar a to a v. -/
theorem parabolicEvaluation_symm_apply (ρ : Hecke n t →ₐ[R] Module.End R V)
    (v : moduleInvariants α t ρ) (a : R) :
    ((parabolicEvaluation α ρ).symm v).val a = a • v.val := rfl

end LeanSF.QtKostka
