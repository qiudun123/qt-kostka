module

public import Papers.QtKostka.VerticalChange

/-!
# The difference in major indices

The leg of the selected box is the weight of its upper neighbor.
When the latter is absent its weight is interpreted as an empty sum.
This also treats shapes with several rows of the same length.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField SignedAlphabet
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ ρ : Nat.Partition n} {k : ℕ} {w : Fin n → Fin k} {u v x : Fin n}

/-- Any cell strictly higher and weakly to the right forces the upper neighbor. -/
theorem upperBox_nonempty (hr : rowAt μ u < rowAt μ x) (hc : colAt μ u ≤ colAt μ x) :
    (upperBox μ u).Nonempty := by
  let a : Cell μ := ⟨(rowAt μ u + 1,colAt μ u),
    (YoungDiagram.ofPartition μ).up_left_mem (Nat.succ_le_of_lt hr) hc (reading μ x).property⟩
  refine ⟨(reading μ).symm a, mem_upperBox.mpr ?_⟩
  rw [rowAt, colAt, Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

/-- Moving down the column increases the leg by exactly one. -/
theorem upperBox_leg (hx : x ∈ upperBox μ u) : leg μ u = leg μ x + 1 := by
  obtain ⟨hr,hc⟩ := mem_upperBox.mp hx
  have he : (Finset.univ.filter fun j => colAt μ u = colAt μ j ∧ rowAt μ u < rowAt μ j) =
      insert x (Finset.univ.filter fun j => colAt μ x = colAt μ j ∧ rowAt μ x < rowAt μ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h₁,h₂⟩
      rcases (show rowAt μ x ≤ rowAt μ j by omega).eq_or_lt with h | h
      · exact .inl (index_ext h.symm (h₁.symm.trans hc.symm))
      · exact .inr ⟨hc.trans h₁,h⟩
    · rintro (rfl | ⟨h₁,h₂⟩)
      · exact ⟨hc.symm,by omega⟩
      · exact ⟨hc.symm.trans h₁,by omega⟩
  rw [leg, leg, he, Finset.card_insert_of_notMem]
  simp

/-- Total weight lost from descents above u, with both boundary cases. -/
theorem upperBox_weight (μ : Nat.Partition n) (u : Fin n) :
    ∑ j ∈ upperBox μ u, (leg μ j + 1) = leg μ u := by
  by_cases h : (upperBox μ u).Nonempty
  · obtain ⟨x,hx⟩ := h
    rw [upperBox_singleton hx, Finset.sum_singleton, upperBox_leg hx]
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, leg]
  symm
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro j hj
  obtain ⟨hc,hr⟩ := (Finset.mem_filter.mp hj).2
  exact h (upperBox_nonempty hr hc.le)

/-- The second sign change adds exactly one to the major index. -/
theorem IsTChoice.major_succ (h : IsTChoice μ w u) (b : Fin n → Bool) (hb : b u = false) :
    majorIndex μ (tRank w (flipSign u b)) = majorIndex μ (tRank w b) + 1 := by
  have he := h.descent_change b hb (fun j => leg μ j + 1)
  rw [upperBox_weight] at he
  unfold majorIndex
  omega

end LeanSF.QtKostka
