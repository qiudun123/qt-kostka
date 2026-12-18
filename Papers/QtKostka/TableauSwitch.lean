module

public import Papers.QtKostka.ContentSeparation

/-!
# Row and column boundaries for exchanging labels

Whenever a switch first violates an increasing condition, the two
labels must be the endpoints of a single edge. The horizontal and
vertical edges give opposite ratios of diagonal values.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {T : StandardWord n} {a b : Fin n} {i : Fin (n-1)}

/-- A strict order broken by an adjacent switch involves exactly the two switched letters. -/
theorem adjacent_broken (hl : T a < T b) (he : adjacentWord i T b ≤ adjacentWord i T a) :
    T a = smallLetter i ∧ T b = largeLetter i :=
  (adjacent_comparison i (T a) (T b)).mp
    ⟨he.lt_of_ne ((adjacentWord i T).injective.ne (ne_of_apply_ne T hl.ne')),
      hl.not_gt⟩

/-- A broken row has the small letter immediately to the left of the large one. -/
theorem TableauRows.broken (h : TableauRows lam T) (hs : ¬ TableauRows lam (adjacentWord i T)) :
    rowAt lam (T.symm (smallLetter i)) = rowAt lam (T.symm (largeLetter i)) ∧
    colAt lam (T.symm (smallLetter i)) + 1 = colAt lam (T.symm (largeLetter i)) := by
  unfold TableauRows at hs
  push Not at hs
  obtain ⟨a,b,hr,hc,he⟩ := hs
  obtain ⟨ha,hb⟩ := adjacent_broken (h hr hc) he
  rw [← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ⟨hr, h.neighbor hr hc (by rw [ha,hb]; rfl)⟩

/-- A broken column has the small letter immediately below the large one. -/
theorem TableauColumns.broken (h : TableauColumns lam T)
    (hs : ¬ TableauColumns lam (adjacentWord i T)) :
    rowAt lam (T.symm (smallLetter i)) + 1 = rowAt lam (T.symm (largeLetter i)) ∧
    colAt lam (T.symm (smallLetter i)) = colAt lam (T.symm (largeLetter i)) := by
  unfold TableauColumns at hs
  push Not at hs
  obtain ⟨a,b,hr,hc,he⟩ := hs
  obtain ⟨ha,hb⟩ := adjacent_broken (h hr hc) he
  rw [← ha, ← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ⟨h.neighbor hr hc (by rw [ha,hb]; rfl), hc⟩

/-- The moving coefficient vanishes at the row boundary. -/
theorem TableauRows.ratio (h : TableauRows lam T) (hs : ¬ TableauRows lam (adjacentWord i T)) :
    tableauValue lam T (largeLetter i) = tau n * tableauValue lam T (smallLetter i) := by
  obtain ⟨hr,hc⟩ := h.broken hs
  apply contentPower_succ.mpr
  have ha := contentIndex_add lam (T.symm (smallLetter i))
  have hb := contentIndex_add lam (T.symm (largeLetter i))
  omega

/-- At the column boundary the moving coefficient vanishes in the opposite direction. -/
theorem TableauColumns.ratio (h : TableauColumns lam T)
    (hs : ¬ TableauColumns lam (adjacentWord i T)) :
    tableauValue lam T (smallLetter i) = tau n * tableauValue lam T (largeLetter i) := by
  obtain ⟨hr,hc⟩ := h.broken hs
  apply contentPower_succ.mpr
  have ha := contentIndex_add lam (T.symm (smallLetter i))
  have hb := contentIndex_add lam (T.symm (largeLetter i))
  omega

end LeanSF.QtKostka
