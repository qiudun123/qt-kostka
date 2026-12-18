module

public import Papers.QtKostka.TableauContent

/-!
# Local separation of tableau values

Values may repeat on a diagonal of an arbitrary shape. The quadratic
and braid relations only require separation among two or three
consecutive labels of a standard tableau.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {T : StandardWord n} {a b : Fin n} {i : Fin (n-1)}

/-- Two positions separated by at most two labels cannot lie on the same diagonal. -/
theorem TableauStandard.content_ne (h : TableauStandard lam T)
    (hl : T a < T b) (hu : (T b).val ≤ (T a).val + 2) :
    contentPower lam a ≠ contentPower lam b := by
  intro he
  have hd := contentPower_eq.mp he
  have ha := contentIndex_add lam a
  have hb := contentIndex_add lam b
  rcases lt_trichotomy (rowAt lam a) (rowAt lam b) with hr | hr | hr
  · exact hu.not_gt (h.corner_gap hr (by omega))
  · exact hl.ne (congrArg T (index_ext hr (by omega)))
  · exact hl.not_ge (h.mono hr.le (by omega))

/-- In label coordinates the diagonal values are distinct throughout each triple. -/
theorem TableauStandard.value_ne (h : TableauStandard lam T)
    (hl : a < b) (hu : b.val ≤ a.val + 2) :
    tableauValue lam T a ≠ tableauValue lam T b := by
  apply h.content_ne (a := T.symm a) (b := T.symm b)
  · rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The denominator of a simple generator never vanishes at a standard tableau. -/
theorem TableauStandard.adjacent_ne (h : TableauStandard lam T) (i : Fin (n-1)) :
    tableauValue lam T (smallLetter i) ≠ tableauValue lam T (largeLetter i) :=
  h.value_ne (smallLetter_lt i) (Nat.le_succ _)

/-- At a permitted switch the two boxes are incomparable in product order. -/
theorem TableauStandard.incomparable (h : TableauStandard lam T)
    (hs : TableauStandard lam (adjacentWord i T))
    (ha : T a = smallLetter i) (hb : T b = largeLetter i) :
    (rowAt lam a < rowAt lam b ∧ colAt lam b < colAt lam a) ∨
    (rowAt lam b < rowAt lam a ∧ colAt lam a < colAt lam b) := by
  have hl : T a < T b := by rw [ha,hb]; exact smallLetter_lt i
  have hu : adjacentWord i T b < adjacentWord i T a := by
    change positionSwap i (T b) < positionSwap i (T a)
    rw [positionSwap_lt]
    exact .inl ⟨hb,ha⟩
  have hn : ¬ (rowAt lam a ≤ rowAt lam b ∧ colAt lam a ≤ colAt lam b) :=
    fun p => hu.not_ge (hs.mono p.1 p.2)
  have hm : ¬ (rowAt lam b ≤ rowAt lam a ∧ colAt lam b ≤ colAt lam a) :=
    fun p => hl.not_ge (h.mono p.1 p.2)
  omega

/-- A permitted switch has nonvanishing moving numerator. -/
theorem TableauStandard.movable (h : TableauStandard lam T)
    (hs : TableauStandard lam (adjacentWord i T)) :
    tableauValue lam T (largeLetter i) ≠ tau n * tableauValue lam T (smallLetter i) := by
  intro he
  let a := T.symm (smallLetter i)
  let b := T.symm (largeLetter i)
  have hd := contentPower_succ.mp
    (show contentPower lam b = tau n * contentPower lam a from he)
  have ha := contentIndex_add lam a
  have hb := contentIndex_add lam b
  have hi := h.incomparable hs (a := a) (b := b) (T.apply_symm_apply _) (T.apply_symm_apply _)
  omega

end LeanSF.QtKostka
