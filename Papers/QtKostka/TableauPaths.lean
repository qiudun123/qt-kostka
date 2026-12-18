module

public import Papers.QtKostka.ContentMoves
public import Papers.QtKostka.WordBlocks

/-!
# Sorting the labels of a row-increasing refinement

Sort the inverse positions inside each prescribed label block.
An inversion of inverse positions can be removed while preserving
strict row increase, even if a column inequality fails.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}
  {w : Fin n → Fin k} {T : StandardWord n} {i : Fin (n-1)}

/-- If inverse positions are increasing on each label block the refinement is canonical. -/
theorem IsRefinement.eq_standardize (h : IsRefinement α w T) (hw : HasContent α w)
    (hs : BlockWeak α T.symm) : T = standardize w := by
  apply (standardize_unique hw T).mp
  refine ⟨h, fun a b hab he => ?_⟩
  by_contra! hn
  have ha := refinement_iff_mem.mp h a
  rw [he] at ha
  have hl := hs (w b) (refinement_iff_mem.mp h b) ha hn
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hl
  exact hab.not_ge hl

/-- A switch bringing inverse positions closer to sorted order preserves row increase. -/
theorem TableauRows.sort_step (h : TableauRows lam T)
    (he : T.symm (largeLetter i) < T.symm (smallLetter i)) :
    TableauRows lam (adjacentWord i T) := by
  by_contra hn
  obtain ⟨hr,hc⟩ := h.broken hn
  exact he.not_gt ((index_lt_iff lam _ _).mpr (.inr ⟨hr,by omega⟩))

/-- The same move removes one ordinary inversion of the inverse positions. -/
theorem inverse_step_less (he : T.symm (largeLetter i) < T.symm (smallLetter i)) :
    ordinaryInversions (adjacentWord i T).symm < ordinaryInversions T.symm :=
  (Nat.lt_succ_self _).trans_eq (swapAdjacentPositions_inversions he)

/-- Sort a row-increasing refinement by internal moves, remaining row-increasing throughout. -/
theorem row_refinement_induction (hw : HasContent α w) {P : StandardWord n → Prop}
    (done : TableauRows lam (standardize w) → P (standardize w))
    (step : ∀ T i, Internal α i → TableauRows lam T → TableauRows lam (adjacentWord i T) →
      P (adjacentWord i T) → P T)
    (h : IsRefinement α w T) (hr : TableauRows lam T) : P T := by
  generalize hx : ordinaryInversions T.symm = m
  induction m using Nat.strong_induction_on generalizing T with
  | h m ih =>
    by_cases hs : BlockWeak α T.symm
    · have he := h.eq_standardize hw hs
      rw [he] at hr ⊢
      exact done hr
    obtain ⟨i,hi,he⟩ := not_blockWeak hs
    have h' := hr.sort_step he
    exact step T i hi hr h' (ih _ ((inverse_step_less he).trans_eq hx) (h.adjacent hi) h' rfl)

/-- The internal eigenvector equations imply equality with the value at the standardization. -/
theorem tableau_fixed_refinement {f : TableauSpace lam}
    (hf : BlockFixed α (tau n) (tableauOperator lam) f)
    (hw : HasContent α w) (h : IsRefinement α w T) (hr : TableauRows lam T) :
    extendTableau lam f T = extendTableau lam f (standardize w) :=
  row_refinement_induction (P := fun S =>
    extendTableau lam f S = extendTableau lam f (standardize w)) hw
    (fun _ => rfl) (fun _ i hi h₁ h₂ ih =>
      (tableau_fixed_rows (hf i hi) h₁ h₂).symm.trans ih) h hr

end LeanSF.QtKostka
