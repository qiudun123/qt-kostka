module

public import Papers.QtKostka.SumInvariants

/-!
# Sign relations in arbitrary direct sums

For a tuple with finite support the inclusion of each of its
components preserves the relations. The component quotient maps
then give the desired isomorphism.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped DirectSum Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {R : Type*} [CommRing R] {ι : Type*}
  {V : ι → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module R (V j)]

/-- A finite-support vector is a relation exactly when each component is one. -/
theorem mem_sum_sign (A : ∀ j, Fin (n-1) → Module.End R (V j))
    (β : Fin k → ℕ) (x : ⨁ j, V j) :
    x ∈ signRelations β (sumGenerators A) ↔ ∀ j, x j ∈ signRelations β (A j) := by
  constructor
  · intro hx j
    exact map_signRelations (U := sumGenerators A) (B := A j) (DirectSum.component R ι V j)
      (fun _ _ => rfl) β hx
  · intro hx
    rw [← DFinsupp.sum_single (f := x)]
    apply Submodule.sum_mem
    intro j _
    exact map_signRelations (U := A j) (B := sumGenerators A) (DirectSum.lof R ι V j)
      (fun i v => (DirectSum.lmap_lof (fun b => A b i) j v).symm) β (hx j)

/-- The kernel of the coordinate quotient is the full sign submodule. -/
theorem sum_sign_ker (A : ∀ j, Fin (n-1) → Module.End R (V j))
    (β : Fin k → ℕ) :
    signRelations β (sumGenerators A) =
      LinearMap.ker (DirectSum.lmap fun j => (signRelations β (A j)).mkQ) := by
  ext x
  rw [mem_sum_sign,LinearMap.mem_ker]
  constructor
  · intro h
    exact DFinsupp.ext fun j => (Submodule.Quotient.mk_eq_zero _).mpr (h j)
  · intro h j
    exact (Submodule.Quotient.mk_eq_zero _).mp
      (congrArg (fun v : ⨁ i, SignQuotient β (A i) => v j) h)

/-- Taking the quotient by the sign relations commutes with any direct sum. -/
noncomputable def sumSignEquiv (A : ∀ j, Fin (n-1) → Module.End R (V j))
    (β : Fin k → ℕ) :
    SignQuotient β (sumGenerators A) ≃ₗ[R] ⨁ j, SignQuotient β (A j) :=
  (Submodule.quotEquivOfEq _ _ (sum_sign_ker A β)).trans
    (LinearMap.quotKerEquivOfSurjective _
      ((DirectSum.lmap_surjective _).mpr fun j => (signRelations β (A j)).mkQ_surjective))

/-- On representatives the isomorphism takes the class of each coordinate. -/
theorem sumSignEquiv_apply (A : ∀ j, Fin (n-1) → Module.End R (V j))
    (β : Fin k → ℕ) (x : ⨁ j, V j) (j : ι) :
    sumSignEquiv A β ((signRelations β (sumGenerators A)).mkQ x) j =
      (signRelations β (A j)).mkQ (x j) := rfl

end LeanSF.QtKostka
