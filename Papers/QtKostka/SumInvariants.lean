module

public import Papers.QtKostka.SignComponents
public import Mathlib.Algebra.DirectSum.Module

/-!
# Block invariants in arbitrary direct sums

The internal equations can be checked coordinatewise. This works
for an arbitrary index set, with finite support in the direct sum,
and for families of endomorphisms without a Hecke hypothesis.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped DirectSum Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {R : Type*} [CommRing R] {ι : Type*}
  {V : ι → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module R (V j)]

/-- Apply the given generators componentwise on the direct sum. -/
def sumGenerators (A : ∀ j, Fin (n-1) → Module.End R (V j)) :
    Fin (n-1) → Module.End R (⨁ j, V j) :=
  fun i => DirectSum.lmap fun j => A j i

/-- Testing the internal eigenvalue equations after each projection. -/
theorem mem_sum_fixed (A : ∀ j, Fin (n-1) → Module.End R (V j))
    (α : Fin k → ℕ) (t : R) (x : ⨁ j, V j) :
    x ∈ fixedSpace α t (sumGenerators A) ↔ ∀ j, x j ∈ fixedSpace α t (A j) := by
  simp only [mem_fixedSpace,BlockFixed]
  constructor
  · exact fun h j i hi => congrArg (fun v : ⨁ j, V j => v j) (h i hi)
  · intro h i hi
    exact DFinsupp.ext fun j => h j i hi

/-- The coordinate inclusions have exactly the invariant space as their range. -/
theorem sum_fixed_range (A : ∀ j, Fin (n-1) → Module.End R (V j))
    (α : Fin k → ℕ) (t : R) :
    LinearMap.range (DirectSum.lmap fun j => (fixedSpace α t (A j)).subtype) =
      fixedSpace α t (sumGenerators A) := by
  ext x
  rw [mem_sum_fixed,DirectSum.range_lmap,Submodule.mem_comap,Submodule.mem_pi]
  simp only [Set.mem_univ,true_implies,Submodule.range_subtype]
  rfl

/-- Block invariants commute with direct sums, via the natural inclusions. -/
noncomputable def sumFixedEquiv (A : ∀ j, Fin (n-1) → Module.End R (V j))
    (α : Fin k → ℕ) (t : R) :
    (⨁ j, fixedSpace α t (A j)) ≃ₗ[R] fixedSpace α t (sumGenerators A) :=
  (LinearEquiv.ofInjective (DirectSum.lmap fun j => (fixedSpace α t (A j)).subtype)
    ((DirectSum.lmap_injective _).mpr fun _ => Subtype.val_injective)).trans
    (LinearEquiv.ofEq _ _ (sum_fixed_range A α t))

/-- The equivalence leaves every displayed coordinate unchanged. -/
theorem sumFixedEquiv_apply (A : ∀ j, Fin (n-1) → Module.End R (V j))
    (α : Fin k → ℕ) (t : R) (x : ⨁ j, fixedSpace α t (A j)) (j : ι) :
    (sumFixedEquiv A α t x).val j = (x j).val := rfl

end LeanSF.QtKostka
