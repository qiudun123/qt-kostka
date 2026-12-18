module

public import Papers.QtKostka.HookUpper
import Mathlib.Tactic.FinCases

/-!
# Placement certificates for finite rows

List the refining permutations by their values, retaining the possibility
that two placements have the same color. The verification tests coverage
as well as the validity and distinctness of every listed permutation.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}

/-- List the underlying maps, before assigning any exponents to the entries. -/
def ListsRefinements (w : ContentWords n α) (s : List (Fin n → Fin n)) : Prop :=
  s.Nodup ∧ ∀ g, g ∈ s ↔ Function.Injective g ∧ ∀ i, g i ∈ labelBlock n α (w.val i)

/-- Describing a content by its displayed vector does not change the list condition. -/
theorem relabel_lists (h : List.ofFn α = List.ofFn β) (w : ContentWords n α)
    (s : List (Fin n → Fin n)) :
    ListsRefinements (relabelContent n h w) s ↔ ListsRefinements w s := by
  obtain rfl := alphabetSize_eq h
  obtain rfl := List.ofFn_injective h
  rfl

/-- Characterization of distinct exponents in terms of the displayed content. -/
theorem relabel_distinct (h : List.ofFn α = List.ofFn β) (e : Fin n → ℕ) :
    BlockDistinct β e ↔ BlockDistinct α e := by
  obtain rfl := alphabetSize_eq h
  obtain rfl := List.ofFn_injective h
  rfl

/-- Place the entries once for each listed refinement. -/
theorem ListsRefinements.placements_eq {w : ContentWords n α} {s : List (Fin n → Fin n)}
    (h : ListsRefinements w s) (e : Fin n → ℕ) :
    placements w e = (s.map (fun g => e ∘ g)).toFinset := by
  ext u
  rw [mem_placements, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨T,ht,rfl⟩
    exact ⟨T,(h.2 _).mpr ⟨T.injective,refinement_iff_mem.mp ht⟩,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨hi,hb⟩ := (h.2 g).mp hg
    let T := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,rfl⟩)
    exact ⟨T,refinement_iff_mem.mpr hb,rfl⟩

/-- If the discard test passes, the placements are distinct. -/
theorem ListsRefinements.nodup {w : ContentWords n α} {s : List (Fin n → Fin n)}
    (h : ListsRefinements w s) {e : Fin n → ℕ} (he : BlockDistinct α e) :
    (s.map fun g => e ∘ g).Nodup := by
  apply List.Nodup.map_on _ h.1
  intro f hf g hg heq
  funext i
  exact he (w.val i) (((h.2 f).mp hf).2 i) (((h.2 g).mp hg).2 i) (congrFun heq i)

/-- The residue list up to permutation, without assuming distinct residues. -/
theorem ListsRefinements.residues {w : ContentWords n α} {s : List (Fin n → Fin n)}
    (h : ListsRefinements w s) {e : Fin n → ℕ} (he : BlockDistinct α e)
    (μ : Nat.Partition n) (z : Color n) :
    (placementResidues μ w e z).Perm (s.map fun g => placementColor μ z (e ∘ g)) := by
  rw [placementResidues, h.placements_eq e]
  simpa only [List.map_map, Function.comp_def] using
    (List.toFinset_toList (h.nodup he)).map (placementColor μ z)

end LeanSF.QtKostka
