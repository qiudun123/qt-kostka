module

public import Papers.QtKostka.RowCollapse

/-!
# Permutation modules inside the regular module

A strict rise or fall in the collapsed word lifts to one in the
singleton word. If the collapsed letters agree, the pulled-back
coefficients agree and give the correct scalar action.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {R : Type*} [CommRing R]

/-- A strict comparison of the collapsed letters holds already before collapse. -/
theorem collapseWord_lt (hα : IsWeakComposition n α) {w : ContentWords n (onesContent n)}
    {i j : Fin n} (h : (collapseWord hα w).val i < (collapseWord hα w).val j) :
    w.val i < w.val j := by
  rw [collapseWord_at, collapseWord_at] at h
  exact lt_of_not_ge fun e => h.not_ge (sortedContent_monotone hα e)

/-- The coefficient pullback respects every generator. -/
theorem rowPullback_move (t : R) (hα : IsWeakComposition n α)
    (i : Fin (n-1)) (f : WordModule R n α) :
    rowPullback R hα (wordGenerator α t i f) =
      wordGenerator (onesContent n) t i (rowPullback R hα f) := by
  funext w
  change wordGenerator α t i f (collapseWord hα w) = _
  have hs : rowPullback R hα f (wordStep i w) = f (wordStep i (collapseWord hα w)) :=
    congrArg f (collapseWord_step hα w i)
  rcases lt_trichotomy ((collapseWord hα w).val (smallLetter i))
      ((collapseWord hα w).val (largeLetter i)) with hl | he | hl
  · rw [wordGenerator_at_le t hl.le, wordGenerator_at_le t (collapseWord_lt hα hl).le, hs]
  · rw [wordGenerator_at_le t he.le, wordStep_equal he, wordGenerator_at_const t _
        (hs.trans (congrArg f (wordStep_equal he)))]
    rfl
  · rw [wordGenerator_at_gt t hl, wordGenerator_at_gt t (collapseWord_lt hα hl), hs]
    rfl

/-- The embedding into the singleton module intertwines all algebra elements. -/
theorem rowPullback_mem (t : R) (hα : IsWeakComposition n α) :
    rowPullback R hα ∈ heckeHom (wordAction n α t) (wordAction n (onesContent n) t) := by
  apply mem_wordHom_iff.mpr
  intro i f
  rw [wordAction_generator, rowPullback_move]

/-- The actual embedding in the left regular representation. -/
noncomputable def rowEmbedding (t : R) (hα : IsWeakComposition n α) :
    WordModule R n α →ₗ[R] Hecke n t :=
  (regularExtension n t).comp (rowPullback R hα)

/-- The regular-module embedding is equivariant. -/
theorem rowEmbedding_action (t : R) (hα : IsWeakComposition n α) (p : Hecke n t)
    (f : WordModule R n α) :
    rowEmbedding t hα (wordAction n α t p f) = p * rowEmbedding t hα f :=
  mem_heckeHom.mp (comp_mem_heckeHom (regularExtension_mem n t) (rowPullback_mem t hα)) p f

/-- Its injectivity follows from the permutation-word coefficients. -/
theorem rowEmbedding_injective (t : R) (hα : IsWeakComposition n α) :
    Function.Injective (rowEmbedding t hα) :=
  (regularWords n t).symm.injective.comp (rowPullback_injective R hα)

end LeanSF.QtKostka
