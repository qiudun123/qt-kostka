module

public import Papers.QtKostka.InducedTensor

/-!
# Left multiplication on the tensor product

The action comes from multiplication on the first tensor factor.
The defining character on the second factor gives the parabolic
eigenvector used to exhibit the isomorphism with the word module.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n k : ℕ} {α : Fin k → ℕ} {R : Type*} [CommRing R] {t : R}

/-- Left multiplication commutes with moving a parabolic factor across the tensor sign. -/
theorem inducedMul_balanced (α : Fin k → ℕ) (y : Hecke n t) :
    ParabolicBalanced α ((inducedTensor α n t).comp (Algebra.lmul R _ y)) := by
  intro x b hb a
  change inducedTensor α n t (y * (x * b)) a = inducedTensor α n t (y * x) _
  rw [← mul_assoc, inducedTensor_balanced α n t _ b hb]

/-- Left multiplication by an element of H descends to the quotient. -/
noncomputable def inducedMul (α : Fin k → ℕ) (y : Hecke n t) :
    Module.End R (InducedModule n α t) :=
  inducedLift (inducedMul_balanced α y)

/-- Evaluation on pure tensors. -/
theorem inducedMul_tensor (α : Fin k → ℕ) (y x : Hecke n t) (a : R) :
    inducedMul α y (inducedTensor α n t x a) = inducedTensor α n t (y * x) a :=
  inducedLift_apply _ _ _

/-- The representation on the induced module before any choice of basis. -/
noncomputable def inducedAction (n : ℕ) (α : Fin k → ℕ) (t : R) :
    Hecke n t →ₐ[R] Module.End R (InducedModule n α t) where
  toFun := inducedMul α
  map_one' := by
    apply induced_ext
    intro x
    rw [inducedMul_tensor, one_mul, Module.End.one_apply]
  map_mul' y z := by
    apply induced_ext
    intro x
    rw [inducedMul_tensor, Module.End.mul_apply, inducedMul_tensor, inducedMul_tensor, mul_assoc]
  map_zero' := by
    apply induced_ext
    intro x
    rw [inducedMul_tensor, zero_mul, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  map_add' y z := by
    apply induced_ext
    intro x
    rw [inducedMul_tensor, add_mul, map_add, LinearMap.add_apply, LinearMap.add_apply,
      inducedMul_tensor, inducedMul_tensor]
  commutes' r := by
    apply induced_ext
    intro x
    rw [inducedMul_tensor, ← Algebra.smul_def, map_smul, LinearMap.smul_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]

/-- The action on the first factor, in particular for every simple generator. -/
theorem inducedAction_tensor (α : Fin k → ℕ) (y x : Hecke n t) (a : R) :
    inducedAction n α t y (inducedTensor α n t x a) = inducedTensor α n t (y * x) a :=
  inducedMul_tensor _ _ _ _

/-- One tensor one. -/
noncomputable def inducedUnit (n : ℕ) (α : Fin k → ℕ) (t : R) :
    InducedModule n α t := inducedTensor α n t 1 1

/-- One tensor one generates all tensors with last entry one. -/
theorem inducedAction_unit (α : Fin k → ℕ) (y : Hecke n t) :
    inducedAction n α t y (inducedUnit n α t) = inducedTensor α n t y 1 := by
  rw [inducedUnit, inducedAction_tensor, mul_one]

/-- The cyclic vector transforms under the parabolic by its trivial character. -/
theorem inducedUnit_invariant (n : ℕ) (α : Fin k → ℕ) (t : R) :
    inducedUnit n α t ∈ moduleInvariants α t (inducedAction n α t) := by
  apply mem_moduleInvariants_iff.mpr
  intro b hb
  rw [inducedAction_unit]
  have he := inducedTensor_balanced α n t 1 b hb 1
  rw [one_mul, mul_one] at he
  rw [he, inducedTensor_scalar]
  rfl

end LeanSF.QtKostka
