module

public import Papers.QtKostka.TableauWords

/-!
# Positions in the rectangle below a cell

A box to the lower left and another to the upper right force two
additional boxes in the diagram. Their labels in a standard tableau
lie strictly in between and are distinct.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {a b : Fin n} {T : StandardWord n}

/-- Existence of a reading position at any coordinates bounded by those of a cell. -/
theorem tableau_position {r c : ℕ} (hr : r ≤ rowAt lam b) (hc : c ≤ colAt lam b) :
    ∃ x, rowAt lam x = r ∧ colAt lam x = c := by
  let u : Cell lam := ⟨(r,c), (YoungDiagram.ofPartition lam).up_left_mem
    hr hc (reading lam b).property⟩
  exact ⟨(reading lam).symm u, by rw [rowAt, Equiv.apply_symm_apply],
    by rw [colAt, Equiv.apply_symm_apply]⟩

/-- Row and column both strictly less imply a label distance of at least three. -/
theorem TableauStandard.corner_gap (h : TableauStandard lam T)
    (hr : rowAt lam a < rowAt lam b) (hc : colAt lam a < colAt lam b) :
    (T a).val + 2 < (T b).val := by
  obtain ⟨x,hx,hy⟩ := tableau_position hr.le (le_refl (colAt lam b))
  obtain ⟨z,hz,hw⟩ := tableau_position (le_refl (rowAt lam b)) hc.le
  have ha := h.1 hx.symm (hc.trans_eq hy.symm)
  have hb := h.2 (hx.trans_lt hr) hy
  have hd := h.2 (hr.trans_eq hz.symm) hw.symm
  have he := h.1 hz (hw.trans_lt hc)
  have hn : T x ≠ T z := T.injective.ne fun e => hr.ne
    (hx.symm.trans ((congrArg (rowAt lam) e).trans hz))
  omega

/-- Comparable positions have labels in the same order. -/
theorem TableauStandard.mono (h : TableauStandard lam T)
    (hr : rowAt lam a ≤ rowAt lam b) (hc : colAt lam a ≤ colAt lam b) :
    T a ≤ T b := by
  rcases hr.eq_or_lt with he | he <;> rcases hc.eq_or_lt with hf | hf
  · exact (congrArg T (index_ext he hf)).le
  · exact (h.1 he hf).le
  · exact (h.2 he hf).le
  · exact (Nat.le_add_right _ 2).trans (h.corner_gap he hf).le

/-- In a row, consecutive labels occupy consecutive columns. -/
theorem TableauRows.neighbor (h : TableauRows lam T)
    (he : rowAt lam a = rowAt lam b) (hc : colAt lam a < colAt lam b)
    (ht : (T a).val + 1 = (T b).val) : colAt lam a + 1 = colAt lam b := by
  by_contra! hn
  obtain ⟨z,hr,hz⟩ := tableau_position he.le (show colAt lam a + 1 ≤ colAt lam b by omega)
  have ha := h hr.symm (show colAt lam a < colAt lam z by omega)
  have hb := h (hr.trans he) (show colAt lam z < colAt lam b by omega)
  omega

/-- In a column, consecutive labels occupy consecutive rows. -/
theorem TableauColumns.neighbor (h : TableauColumns lam T)
    (hr : rowAt lam a < rowAt lam b) (he : colAt lam a = colAt lam b)
    (ht : (T a).val + 1 = (T b).val) : rowAt lam a + 1 = rowAt lam b := by
  by_contra! hn
  obtain ⟨z,hz,hc⟩ := tableau_position (show rowAt lam a + 1 ≤ rowAt lam b by omega) he.le
  have ha := h (show rowAt lam a < rowAt lam z by omega) hc.symm
  have hb := h (show rowAt lam z < rowAt lam b by omega) (hc.trans he)
  omega

end LeanSF.QtKostka
