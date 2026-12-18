module

public import Papers.QtKostka.TableauSpectrum

/-!
# Coordinate projectors in the presented algebra

Successively separate all other tableaux at once, across the entire
set of shapes. Only the action of the resulting element is needed to
construct the matrix units.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- Finite induction killing a prescribed set of coordinates while retaining x. -/
theorem tableau_project_finset (x : ShapedTableau n) (s : Finset (ShapedTableau n))
    (hx : x ∉ s) :
    ∃ p : Hecke n (tau n), (∀ f, tableauRead x p f = f x.2) ∧
      ∀ y ∈ s, ∀ f, tableauRead y p f = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,fun f => ?_,fun _ h => (Finset.notMem_empty _ h).elim⟩
    rw [tableauRead, map_one, Module.End.one_apply]
  | @insert y s _ ih =>
    rw [Finset.mem_insert, not_or] at hx
    obtain ⟨p,hp,hs⟩ := ih hx.2
    obtain ⟨q,hq,hy,hr⟩ := tableau_separate_step hx.1 p
    refine ⟨q,fun f => (hq f).trans (hp f),?_⟩
    intro z hz f
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hy f
    · exact hr z f (hs z hz f)

/-- Existence of a simultaneous projector indexed by the shape and the tableau. -/
theorem tableau_project_exists (x : ShapedTableau n) :
    ∃ p : Hecke n (tau n), (∀ f, tableauRead x p f = f x.2) ∧
      ∀ y, y ≠ x → ∀ f, tableauRead y p f = 0 := by
  obtain ⟨p,hp,hs⟩ := tableau_project_finset x (Finset.univ.erase x) (Finset.notMem_erase _ _)
  exact ⟨p,hp,fun y hy => hs y (Finset.mem_erase.mpr ⟨hy,Finset.mem_univ _⟩)⟩

/-- A preimage of the simultaneous coordinate projection. -/
noncomputable def tableauProjector (x : SYT lam) : Hecke n (tau n) :=
  (tableau_project_exists ⟨lam,x⟩).choose

/-- The selected coordinate is unchanged. -/
theorem tableauProjector_self (x : SYT lam) (f : TableauSpace lam) :
    tableauAction lam (tableauProjector x) f x = f x :=
  (tableau_project_exists ⟨lam,x⟩).choose_spec.1 f

/-- A different coordinate in the same shape is annihilated. -/
theorem tableauProjector_other {x y : SYT lam} (h : y ≠ x) (f : TableauSpace lam) :
    tableauAction lam (tableauProjector x) f y = 0 :=
  (tableau_project_exists ⟨lam,x⟩).choose_spec.2 ⟨lam,y⟩
    (fun he => h (by simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using he)) f

/-- The projector acts by zero in every different shape. -/
theorem tableauProjector_off {μ : Nat.Partition n} (x : SYT lam) (h : μ ≠ lam) :
    tableauAction μ (tableauProjector x) = 0 := by
  apply LinearMap.ext
  intro f
  funext y
  exact (tableau_project_exists ⟨lam,x⟩).choose_spec.2 ⟨μ,y⟩
    (fun he => h (congrArg Sigma.fst he)) f

end LeanSF.QtKostka
