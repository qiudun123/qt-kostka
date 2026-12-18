module

public import Papers.QtKostka.WordBraid
public import SymmetricFunctions.Core.Algebra

/-!
# The Hecke action on words of a prescribed content

The local braid calculation now applies to the actual basis vectors.
Together with the distant and quadratic relations this gives a unital
representation of the same presented algebra used on the descent fibers.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {R : Type*} [CommRing R] {α : Fin k → ℕ}

/-- The braid relation on actual position moves of a word of any content. -/
theorem wordMove_braid (α : Fin k → ℕ) (t : R) {i j a : Fin n}
    (hij : i ≠ j) (hja : j ≠ a) (hia : i ≠ a) :
    wordMove α t i j * wordMove α t j a * wordMove α t i j =
      wordMove α t j a * wordMove α t i j * wordMove α t j a := by
  apply (wordBasis R n α).ext
  intro w
  simp only [Module.End.mul_apply, wordMove_basis, map_wordRule, positionMove_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hij hia,
    Equiv.swap_apply_of_ne_of_ne hia.symm hja.symm,
    positionMove_twice, positionMove_braid hij hja hia]
  exact wordRule_braid t _ _ _ _ _ _ _ _ _

/-- The generators on the word basis satisfy exactly the presentation of Definition 4.1. -/
theorem wordGenerator_relations (n : ℕ) (α : Fin k → ℕ) (t : R) :
    TypeAHecke.Relations n t (wordGenerator α t) := by
  refine ⟨fun i => wordMove_square _ _ _ _, ?_, ?_⟩
  · intro i j h
    have he : largeLetter i = smallLetter j := Fin.ext h
    have hl := smallLetter_lt i
    rw [he] at hl
    have hr := smallLetter_lt j
    unfold wordGenerator
    rw [he]
    exact wordMove_braid α t hl.ne hr.ne (hl.trans hr).ne
  · intro i j h
    have hl := smallLetter_lt i
    have hm : largeLetter i < smallLetter j := h
    have hr := smallLetter_lt j
    exact wordMove_commute α t (hl.trans hm).ne ((hl.trans hm).trans hr).ne hm.ne (hm.trans hr).ne

/-- The representation of the full algebra on words of content α. -/
noncomputable def wordAction (n : ℕ) (α : Fin k → ℕ) (t : R) :
    TypeAHecke.Hecke n t →ₐ[R] Module.End R (WordModule R n α) :=
  TypeAHecke.lift (wordGenerator_relations n α t)

/-- Simple generators act by the explicit linear maps. -/
theorem wordAction_generator (n : ℕ) (α : Fin k → ℕ) (t : R) (i : Fin (n-1)) :
    wordAction n α t (TypeAHecke.generator n t i) = wordGenerator α t i :=
  TypeAHecke.lift_generator _ i

/-- Formula (63), with the choice of root and the three displayed cases. -/
theorem wordAction_basis (t : R) (i : Fin (n-1)) (w : ContentWords n α) :
    wordAction n α t (TypeAHecke.generator n t i) (wordBasis R n α w) =
      if w.val (smallLetter i) < w.val (largeLetter i) then wordBasis R n α (wordStep i w)
      else if w.val (smallLetter i) = w.val (largeLetter i) then t • wordBasis R n α w
      else (t-1) • wordBasis R n α w + t • wordBasis R n α (wordStep i w) := by
  rw [wordAction_generator, wordGenerator_basis, wordRule]

/-- The ascending coefficient is one. -/
theorem wordGenerator_rise (t : R) {i : Fin (n-1)} {w : ContentWords n α}
    (h : w.val (smallLetter i) < w.val (largeLetter i)) :
    wordGenerator α t i (wordBasis R n α w) = wordBasis R n α (wordStep i w) := by
  rw [wordGenerator_basis, wordRule_lt t h]

/-- The scalar branch when the entries agree. -/
theorem wordGenerator_equal (t : R) {i : Fin (n-1)} {w : ContentWords n α}
    (h : w.val (smallLetter i) = w.val (largeLetter i)) :
    wordGenerator α t i (wordBasis R n α w) = t • wordBasis R n α w := by
  rw [wordGenerator_basis, h, wordRule_eq]

/-- The two summands for a decreasing pair. -/
theorem wordGenerator_fall (t : R) {i : Fin (n-1)} {w : ContentWords n α}
    (h : w.val (largeLetter i) < w.val (smallLetter i)) :
    wordGenerator α t i (wordBasis R n α w) =
      (t-1) • wordBasis R n α w + t • wordBasis R n α (wordStep i w) := by
  rw [wordGenerator_basis, wordRule_gt t h]

end LeanSF.QtKostka
