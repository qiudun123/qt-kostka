module

public import Papers.QtKostka.MurphyAction

/-!
# Recovering positions from diagonal contents

We compare tableaux of possibly different shapes. A box farther up
and to the right on the same diagonal forces the other box to occur
at a strictly earlier label in that tableau.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- The row and column of the label a. -/
noncomputable def tableauLocation (x : SYT lam) (a : Fin n) : ℕ × ℕ :=
  (reading lam (x.val.symm a)).val

/-- The row is the first coordinate of the recovered position. -/
theorem tableauLocation_fst (x : SYT lam) (a : Fin n) :
    (tableauLocation x a).1 = rowAt lam (x.val.symm a) := rfl

/-- The column is the second coordinate of the recovered position. -/
theorem tableauLocation_snd (x : SYT lam) (a : Fin n) :
    (tableauLocation x a).2 = colAt lam (x.val.symm a) := rfl

/-- Each occupied position determines its label uniquely. -/
theorem tableauLocation_injective (x : SYT lam) : Function.Injective (tableauLocation x) :=
  fun _ _ h => x.val.symm.injective ((reading lam).injective (Subtype.ext h))

/-- The locations enumerate all cells of the shape. -/
theorem mem_location_iff (x : SYT lam) (p : ℕ × ℕ) :
    p ∈ (YoungDiagram.ofPartition lam).cells ↔ ∃ a, tableauLocation x a = p := by
  constructor
  · intro hp
    refine ⟨x.val ((reading lam).symm ⟨p,hp⟩),?_⟩
    rw [tableauLocation, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  · rintro ⟨a,rfl⟩
    exact (reading lam (x.val.symm a)).property

/-- A box strictly to the lower left occurs at some earlier label. -/
theorem tableauLocation_earlier (x : SYT lam) {a : Fin n} {p : ℕ × ℕ}
    (hr : p.1 < (tableauLocation x a).1) (hc : p.2 < (tableauLocation x a).2) :
    ∃ b < a, tableauLocation x b = p := by
  rw [tableauLocation_fst] at hr
  rw [tableauLocation_snd] at hc
  obtain ⟨z,hz,hw⟩ := tableau_position hr.le hc.le
  have hh := x.property.corner_gap (hz.trans_lt hr) (hw.trans_lt hc)
  rw [Equiv.apply_symm_apply] at hh
  refine ⟨x.val z, by omega, ?_⟩
  rw [tableauLocation, Equiv.symm_apply_apply]
  exact Prod.ext hz hw

/-- Previously identified positions rule out a discrepancy to the lower left. -/
theorem no_earlier_location (x : SYT lam) (y : SYT μ) {a : Fin n}
    (h : ∀ b < a, tableauLocation x b = tableauLocation y b)
    (hr : (tableauLocation y a).1 < (tableauLocation x a).1)
    (hc : (tableauLocation y a).2 < (tableauLocation x a).2) : False := by
  obtain ⟨b,hb,he⟩ := tableauLocation_earlier x hr hc
  exact hb.ne (tableauLocation_injective y ((h b hb).symm.trans he))

end LeanSF.QtKostka
