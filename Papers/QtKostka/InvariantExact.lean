module

public import Papers.QtKostka.RestrictedGenerators
public import Mathlib.Algebra.Exact.Basic

/-!
# Exactness of the internal invariants functor

The arrows here are restrictions of the inclusion and quotient maps.
The geometric sums prove surjectivity in the given field, independently
of the classification of the simple modules.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : Fin (n - 1) → Module.End R V} {P : Submodule R V}

/-- Invariants of the entire space of a generator representation. -/
abbrev fixedSpace (α : Fin k → ℕ) (t : R) (A : Fin (n - 1) → Module.End R V) :=
  blockInvariants α t A ⊤

/-- The original eigenvector equations cut out the invariant module. -/
theorem mem_fixedSpace {α : Fin k → ℕ} {t : R} {v : V} :
    v ∈ fixedSpace α t A ↔ BlockFixed α t A v :=
  (mem_blockInvariants.trans (and_iff_right (Submodule.mem_top : v ∈ (⊤ : Submodule R V))))

/-- The canonical inclusion on invariants. -/
def fixedInclusion (α : Fin k → ℕ) (t : R) (h : GeneratorStable A P) :
    fixedSpace α t (restrictedGenerators h) →ₗ[R] fixedSpace α t A :=
  P.subtype.restrict (by
    intro v hv
    apply mem_fixedSpace.mpr
    intro i hi
    exact congrArg Subtype.val (mem_fixedSpace.mp hv i hi))

/-- The canonical quotient map on invariants. -/
noncomputable def fixedProjection (α : Fin k → ℕ) (t : R) (h : GeneratorStable A P) :
    fixedSpace α t A →ₗ[R] fixedSpace α t (quotientGenerators h) :=
  P.mkQ.restrict (by
    intro v hv
    apply mem_fixedSpace.mpr
    intro i hi
    rw [quotientGenerators_apply, mem_fixedSpace.mp hv i hi, map_smul])

/-- Injectivity of the first arrow. -/
theorem fixedInclusion_injective (α : Fin k → ℕ) (t : R) (h : GeneratorStable A P) :
    Function.Injective (fixedInclusion α t h) :=
  fun _ _ e => by
    have he := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext he)

/-- Exactness in the middle does not depend on nonvanishing of the geometric sums. -/
theorem fixed_exact (α : Fin k → ℕ) (t : R) (h : GeneratorStable A P) :
    Function.Exact (fixedInclusion α t h) (fixedProjection α t h) := by
  intro v
  constructor
  · intro he
    have hv : v.val ∈ P := (Submodule.Quotient.mk_eq_zero P).mp (congrArg Subtype.val he)
    let u : P := ⟨v.val, hv⟩
    have hu : u ∈ fixedSpace α t (restrictedGenerators h) := by
      apply mem_fixedSpace.mpr
      intro i hi
      exact Subtype.ext (mem_fixedSpace.mp v.property i hi)
    exact ⟨⟨u, hu⟩, Subtype.ext rfl⟩
  · rintro ⟨u, rfl⟩
    exact Subtype.ext ((Submodule.Quotient.mk_eq_zero P).mpr u.val.property)

section Color

variable {Y : Type*} [AddCommGroup Y] [Module (ColorField n) Y]
  {U : Fin (n - 1) → Module.End (ColorField n) Y} {Z : Submodule (ColorField n) Y}

/-- Every invariant coset has an invariant representative over the color field. -/
theorem fixedProjection_surjective (α : Fin k → ℕ) (ha : TypeAHecke.Relations n (tau n) U)
    (h : GeneratorStable U Z) : Function.Surjective (fixedProjection α (tau n) h) := by
  intro w
  have hw := mem_fixedSpace.mp w.property
  obtain ⟨v, hv, hf⟩ := invariant_lift ha Z.mkQ
    (fun i _ v => (quotientGenerators_apply h i v).symm) hw (Z.mkQ_surjective w.val)
  exact ⟨⟨v, mem_fixedSpace.mpr hf⟩, Subtype.ext hv⟩

end Color

/-- Lemma 4.5 for a representation of the algebra and a stable submodule.
There is no finite-dimensionality requirement on the module. -/
def LiftInvariants : Prop :=
  ∀ (n k : ℕ) (α : Fin k → ℕ) (Y : Type*) [AddCommGroup Y] [Module (ColorField n) Y]
    (ρ : TypeAHecke.Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) Y)
    (Z : Submodule (ColorField n) Y)
    (h : GeneratorStable (fun i => ρ (TypeAHecke.generator n (tau n) i)) Z),
    Function.Injective (fixedInclusion α (tau n) h) ∧
      Function.Exact (fixedInclusion α (tau n) h) (fixedProjection α (tau n) h) ∧
      Function.Surjective (fixedProjection α (tau n) h)

/-- Exactness via the explicit invariant lift. -/
theorem liftInvariants : LiftInvariants := by
  intro n k α Y _ _ ρ Z h
  exact ⟨fixedInclusion_injective α (tau n) h, fixed_exact α (tau n) h,
    fixedProjection_surjective α (TypeAHecke.map_relations ρ) h⟩

end LeanSF.QtKostka
