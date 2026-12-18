module

public import Papers.QtKostka.WordSignAction

/-!
# Classes in the sign quotient of the permutation module

Internal strict descents can be removed without changing the class.
When equal letters become adjacent in a sorted word, the scalar
relation kills its class since the eigenvalues are distinct.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
    {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    {B : Module.Basis (ContentWords n α) K V} {U : Fin (n-1) → Module.End K V}
    {t : K} {w : ContentWords n α} {i : Fin (n-1)}

/-- The class of a prescribed basis vector. -/
noncomputable def signClass (β : Fin l → ℕ) (U : Fin (n-1) → Module.End K V)
    (B : Module.Basis (ContentWords n α) K V) (w : ContentWords n α) :
    SignQuotient β U := (signRelations β U).mkQ (B w)

omit [CharP K 2] in
/-- Each internal generator plus the identity vanishes in the quotient. -/
theorem sign_mk_zero (U : Fin (n-1) → Module.End K V) (hi : Internal β i) (v : V) :
    (signRelations β U).mkQ (U i v + v) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (signRelations_le.mp le_rfl i hi v)

/-- At a strict rise the two classes are equal. -/
theorem IsWordAction.class_rise (h : IsWordAction B t U) (hi : Internal β i)
    (hr : w.val (smallLetter i) < w.val (largeLetter i)) :
    signClass β U B w = signClass β U B (wordStep i w) := by
  have hz := sign_mk_zero U hi (B w)
  rw [h.sign_rise hr, map_sub, sub_eq_zero] at hz
  exact hz

/-- At a strict descent use the ascending branch starting at the exchanged word. -/
theorem IsWordAction.class_fall (h : IsWordAction B t U) (hi : Internal β i)
    (hf : w.val (largeLetter i) < w.val (smallLetter i)) :
    signClass β U B w = signClass β U B (wordStep i w) := by
  have hr : (wordStep i w).val (smallLetter i) < (wordStep i w).val (largeLetter i) := by
    rw [wordStep_small, wordStep_large]
    exact hf
  rw [h.class_rise hi hr, wordStep_twice]

/-- Successive internal exchanges leave exactly the class of the sorted representative. -/
theorem IsWordAction.class_sort (h : IsWordAction B t U) (hβ : IsWeakComposition n β)
    (w : ContentWords n α) : signClass β U B w = signClass β U B (blockSort β w) := by
  induction w using blockWord_induction β with
  | done x hx => rw [blockSort_fixed hβ hx]
  | step x i hi hf ih => rw [h.class_fall hi hf, ih, blockSort_step hβ hi]

omit [CharP K 2] in
/-- Equal internal neighbors annihilate the class. -/
theorem IsWordAction.class_equal (h : IsWordAction B t U) (ht : 1+t ≠ 0)
    (hi : Internal β i) (he : w.val (smallLetter i) = w.val (largeLetter i)) :
    signClass β U B w = 0 := by
  have hz := sign_mk_zero U hi (B w)
  rw [h.sign_equal he, map_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left ht

/-- A word with a non-strict sorted representative has zero class. -/
theorem IsWordAction.class_zero (h : IsWordAction B t U)
    (ht : 1 < n → 1+t ≠ 0) (hβ : IsWeakComposition n β)
    (hw : ¬ BlockStrict β (blockSort β w).val) :
    signClass β U B w = 0 := by
  obtain ⟨i,hi,he⟩ := (blockSort_weak β w).repeated hw
  rw [h.class_sort hβ]
  exact h.class_equal (ht (by have := i.isLt; omega)) hi he

end LeanSF.QtKostka
