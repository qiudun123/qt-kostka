module

public import Papers.QtKostka.WordRowDescent

/-!
# Identifying letters within each row block

Collapse a permutation word by the sorted block labels. Each word
in the given content has a standardization, so pullback along this
collapse is injective.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {R : Type*} [CommRing R]

/-- The permutation recorded by a singleton word has the same letters. -/
theorem ones_standardize (w : ContentWords n (onesContent n)) :
    ⇑(standardize w.val) = w.val :=
  (refines_ones_iff _ _).mp (standardize_refines w.property)

/-- The prescribed content word belonging to a singleton refinement. -/
noncomputable def collapseWord (hα : IsWeakComposition n α)
    (w : ContentWords n (onesContent n)) : ContentWords n α :=
  ⟨underlyingWord hα (standardize w.val), underlyingWord_content hα _⟩

/-- Collapsing a letter uses exactly the sorted word at that letter's index. -/
theorem collapseWord_at (hα : IsWeakComposition n α) (w : ContentWords n (onesContent n))
    (i : Fin n) : (collapseWord hα w).val i = (sortedContent hα).val (w.val i) := by
  have h := refinement_iff_mem.mp (underlyingWord_refines hα (standardize w.val)) i
  rw [ones_standardize w] at h
  exact (sortedContent_at hα h).symm

/-- The permutation coming from the original standardization is a right inverse. -/
theorem collapseWord_surjective (hα : IsWeakComposition n α) :
    Function.Surjective (collapseWord hα) := by
  intro v
  let T := standardize v.val
  refine ⟨standardOnesEquiv n T,?_⟩
  apply Subtype.ext
  funext i
  rw [collapseWord_at]
  exact sortedContent_at hα (refinement_iff_mem.mp (standardize_refines v.property) i)

/-- Collapsing the letters does not change the positions being exchanged. -/
theorem collapseWord_step (hα : IsWeakComposition n α) (w : ContentWords n (onesContent n))
    (i : Fin (n-1)) : collapseWord hα (wordStep i w) = wordStep i (collapseWord hα w) := by
  apply Subtype.ext
  funext j
  rw [collapseWord_at, wordStep, wordStep, positionMove_apply, positionMove_apply,
    collapseWord_at]

/-- Extend by constant coefficients on the entire refinement class of each word. -/
noncomputable def rowPullback (R : Type*) [CommRing R] (hα : IsWeakComposition n α) :
    WordModule R n α →ₗ[R] WordModule R n (onesContent n) where
  toFun f w := f (collapseWord hα w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- All coefficients can be recovered after pullback. -/
theorem rowPullback_injective (R : Type*) [CommRing R] (hα : IsWeakComposition n α) :
    Function.Injective (rowPullback R hα) := by
  intro f g he
  funext v
  obtain ⟨w,rfl⟩ := collapseWord_surjective hα v
  exact congrFun he w

end LeanSF.QtKostka
