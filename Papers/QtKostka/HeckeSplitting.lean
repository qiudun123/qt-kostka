module

public import Papers.QtKostka.TableauIsomorphism
public import Papers.QtKostka.InvariantExact
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Splittings of arbitrary Hecke modules

Pass from the explicit simultaneous tableau actions to semisimplicity
of the presented algebra. The exact sequence may involve modules of
arbitrary dimension.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- Semisimplicity over the actual ground field, via the split product isomorphism. -/
theorem hecke_semisimple (n : ℕ) : IsSemisimpleRing (Hecke n (tau n)) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ (nu : Nat.Partition n) :
      IsSemisimpleRing (Module.End (ColorField n) (TableauSpace nu)) :=
    IsSemisimpleRing.moduleEnd _ _
  exact (tableauIsomorphism n).symm.toRingEquiv.isSemisimpleRing

/-- Every short exact sequence splits by a linear isomorphism respecting both arrows. -/
theorem hecke_short_exact_splits {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module (Hecke n (tau n)) U] [Module (Hecke n (tau n)) V] [Module (Hecke n (tau n)) W]
    {f : U →ₗ[Hecke n (tau n)] V} {g : V →ₗ[Hecke n (tau n)] W}
    (hf : Function.Injective f) (he : Function.Exact f g) (hg : Function.Surjective g) :
    ∃ e : V ≃ₗ[Hecke n (tau n)] U × W,
      f = e.symm ∘ₗ LinearMap.inl _ U W ∧ g = LinearMap.snd _ U W ∘ₗ e := by
  let _ := hecke_semisimple n
  obtain ⟨l,hl⟩ := IsSemisimpleModule.lifting_property g hg LinearMap.id
  exact ⟨_,(he.splitSurjectiveEquiv hf ⟨l,hl⟩).2⟩

end LeanSF.QtKostka
