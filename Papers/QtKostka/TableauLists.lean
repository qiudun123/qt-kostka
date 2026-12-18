module

public import Papers.QtKostka.DescentInventory

/-!
# Exactness of every descent-list deletion

The original word count splits into the odd contribution and the
requested copies of earlier lists. Thus every prefix of deletions is
legal and the final multiset is determined without using truncated
arithmetic on an insufficient input.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ}

/-- The initial multiset is exactly the odd multiset plus all requested copies. -/
theorem descentInput_eq (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    descentInput μ d lam = oddInventory μ d lam + deletionDemand μ d lam := by
  apply Multiset.ext.mpr
  intro D
  rw [count_descentInput, exactContent_card_sum μ D d (rows_total lam),
    kostka_sum_earlier lam (fun ν => (exactOdd ν μ d D).card),
    Multiset.count_add, count_oddInventory, deletionDemand, Multiset.count_sum']
  congr 1
  apply Finset.sum_congr rfl
  intro ν hν
  rw [Multiset.count_nsmul, descentInventory_sub, descentInput_eq μ d ν,
    Multiset.add_sub_cancel_right, count_oddInventory]
termination_by (earlierShapes lam).card
decreasing_by exact earlierShapes_lt hν

/-- Every copy required by the algorithm exists. -/
theorem deletionDemand_le (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    deletionDemand μ d lam ≤ descentInput μ d lam := by
  rw [descentInput_eq]
  exact le_add_self

/-- After any partial deletion there are enough copies to finish the prescribed removals. -/
theorem deletion_remaining (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n)
    {s : Multiset (Finset (Fin n))} (h : s ≤ deletionDemand μ d lam) :
    descentInput μ d lam - s = oddInventory μ d lam + (deletionDemand μ d lam - s) := by
  rw [descentInput_eq, Multiset.add_sub_assoc h]

/-- The whole algorithm leaves one entry per odd word. -/
theorem descentInventory_eq (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    descentInventory μ d lam = oddInventory μ d lam := by
  rw [descentInventory_sub, descentInput_eq, Multiset.add_sub_cancel_right]

/-- The completed list has the same length as the tableau list. -/
theorem descentInventory_card (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    (descentInventory μ d lam).card = (cochargeLevel lam d).card := by
  rw [descentInventory_eq, oddInventory, Multiset.card_map, ← Finset.card_def, cochargeLevel_card lam μ]

/-- Proposition 6.2, including every requested deletion and the full multiset assertion. -/
def TableauLists : Prop :=
  ∀ (n : ℕ) (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n),
    deletionDemand μ d lam ≤ descentInput μ d lam ∧
    descentInventory μ d lam = (oddLevel lam μ d).val.map (fun w => descents μ w.val) ∧
    (descentInventory μ d lam).card = (cochargeLevel lam d).card

/-- The simultaneous assertions on the two lists. -/
theorem tableauLists : TableauLists := by
  intro n μ d lam
  exact ⟨deletionDemand_le μ d lam, descentInventory_eq μ d lam, descentInventory_card μ d lam⟩

end LeanSF.QtKostka
