module

public import Papers.QtKostka.TableauPaths

/-!
# Coordinates on semistandard words

Extend a function by zero outside the semistandard fillings, then
read it on each standard tableau after collapsing the prescribed
blocks of labels. This defines the inverse to evaluation.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}
  {T : StandardWord n}

/-- The ordinary word underlying a tableau, including its content certificate. -/
noncomputable def collapsedWord (hα : IsWeakComposition n α) (T : StandardWord n) :
    ContentWords n α := ⟨underlyingWord hα T, underlyingWord_content hα T⟩

/-- Collapsing a refinement recovers the original word. -/
theorem collapsedWord_eq (hα : IsWeakComposition n α) {w : ContentWords n α}
    (h : IsRefinement α w.val T) : collapsedWord hα T = w :=
  Subtype.ext (h.underlying_eq hα)

/-- An internal swap does not change the underlying word. -/
theorem collapsedWord_adjacent (hα : IsWeakComposition n α) {i : Fin (n-1)}
    (hi : Internal α i) (T : StandardWord n) :
    collapsedWord hα (adjacentWord i T) = collapsedWord hα T :=
  collapsedWord_eq hα ((underlyingWord_refines hα T).adjacent hi)

/-- Extend a semistandard coordinate function to the set of all words of its content. -/
noncomputable def extendSemistandard (lam : Nat.Partition n) (α : Fin k → ℕ) :
    (SSYT lam α → ColorField n) →ₗ[ColorField n] (ContentWords n α → ColorField n) where
  toFun f w := if h : SemistandardWord lam w.val then f ⟨w,h⟩ else 0
  map_add' f g := by
    funext w
    by_cases h : SemistandardWord lam w.val <;> simp [h]
  map_smul' a f := by
    funext w
    by_cases h : SemistandardWord lam w.val <;> simp [h]

/-- Evaluate the extended function after replacing labels by their block letters. -/
noncomputable def tableauExpand (lam : Nat.Partition n) (hα : IsWeakComposition n α) :
    (SSYT lam α → ColorField n) →ₗ[ColorField n] TableauSpace lam :=
  (LinearMap.funLeft (ColorField n) (ColorField n)
    (fun x : SYT lam => collapsedWord hα x.val)).comp (extendSemistandard lam α)

/-- Every refinement of a semistandard word satisfies all column inequalities. -/
theorem refinement_columns {w : Fin n → Fin k} (h : IsRefinement α w T)
    (hw : SemistandardWord lam w) : TableauColumns lam T :=
  fun _ _ hr hc => h.lt (hw.2 hr hc)

/-- On a permutation with increasing rows this extended formula also holds when columns fail. -/
theorem tableauExpand_extended (hα : IsWeakComposition n α)
    (f : SSYT lam α → ColorField n) (h : TableauRows lam T) :
    extendTableau lam (tableauExpand lam hα f) T =
      extendSemistandard lam α f (collapsedWord hα T) := by
  by_cases hc : TableauColumns lam T
  · exact extendTableau_on (tableauExpand lam hα f) ⟨T,h,hc⟩
  rw [extendTableau_off _ (show ¬ TableauStandard lam T from fun hs => hc hs.2)]
  symm
  exact dite_eq_right (show ¬ SemistandardWord lam (collapsedWord hα T).val from
    fun hs => hc (refinement_columns (underlyingWord_refines hα T) hs))

end LeanSF.QtKostka
