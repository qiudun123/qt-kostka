module

public import Papers.QtKostka.MixedAttacks

/-!
# Splitting the inversion number

The mixed part counts middle positions once. All other pairs
except those internal to the free set have fixed comparisons.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k} {P : Finset (Fin n × Fin n)} {V F : Finset (Fin n)}

/-- The two sums together count one inversion per free middle position. -/
theorem mixed_card (hm : width μ ≤ 2) (hp : VerticalPairs μ P)
    (h : LetterMatching i w (activePrefix p i w) P)
    (hF : F = unpaired (activePrefix p i w) P) :
    (entering μ w (activePrefix p i w) F).card + (leaving μ w (activePrefix p i w) F).card =
      (F.filter (IsMiddle μ P)).card := by
  rw [entering_card hm h hF,leaving_card hm hp h hF,Finset.card_filter,Finset.card_filter,
    Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ∈ activePrefix p i w := unpaired_subset _ P (hF ▸ hj)
  rcases (mem_activePrefix.mp hj').2 with he | he <;>
    simp [he,(left_lt_right i).ne,(left_lt_right i).ne']

/-- Pairs outside V or with neither endpoint free. -/
noncomputable def fixedAttacks (μ : Nat.Partition n) (w : Fin n → Fin k) (V F : Finset (Fin n)) :=
  (inversionPairs μ w).filter fun e =>
    ¬(e.1 ∈ V ∧ e.2 ∈ V) ∨ e.1 ∉ F ∧ e.2 ∉ F

/-- A partition of all attacking inversions, before any recoloring. -/
theorem inversionCount_split (μ : Nat.Partition n) (w : Fin n → Fin k)
    (hF : F ⊆ V) :
    inversionCount μ w = (fixedAttacks μ w V F).card +
      ((entering μ w V F).card + (leaving μ w V F).card) + (freeAttacks μ w F).card := by
  simp only [inversionCount,fixedAttacks,entering,leaving,freeAttacks,Finset.card_filter,
    ← Finset.sum_add_distrib]
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro e _
  have ha : e.1 ∈ F → e.1 ∈ V := fun h => hF h
  have hb : e.2 ∈ F → e.2 ∈ V := fun h => hF h
  split_ifs <;> first | rfl | tauto

/-- Edges outside the active prefix or away from the free positions do not change. -/
theorem Recolors.fixedAttacks_eq (hv : Recolors p i w v) (hm : width μ ≤ 2)
    (hf : FinalFailure p i w) (fix : ∀ a, a ∉ F → v a = w a) :
    fixedAttacks μ v (activePrefix p i w) F = fixedAttacks μ w (activePrefix p i w) F := by
  ext e
  rw [fixedAttacks,fixedAttacks,Finset.mem_filter,Finset.mem_filter,mem_inversionPairs,
    mem_inversionPairs]
  apply and_congr_left
  intro he
  apply and_congr_right
  intro ht
  rcases he with he | he
  · exact hv.comparison (μ := μ) hf ((attacks_iff _ _ _).mp ht).1
      (by rw [attack_step hm ht]; omega) he
  · rw [fix _ he.1,fix _ he.2]

/-- Inversions not internal to the free set. -/
noncomputable def outsideCount (μ : Nat.Partition n) (F : Finset (Fin n))
    (w : Fin n → Fin k) : ℕ := inversionCount μ w - (freeAttacks μ w F).card

/-- The free count is a summand, even without assumptions on the word. -/
theorem outsideCount_add (μ : Nat.Partition n) (F : Finset (Fin n)) (w : Fin n → Fin k) :
    outsideCount μ F w + (freeAttacks μ w F).card = inversionCount μ w :=
  Nat.sub_add_cancel (Finset.card_le_card (Finset.filter_subset _ _))

/-- Formula independent of the free letters. -/
theorem outsideCount_eq (hm : width μ ≤ 2) (hp : VerticalPairs μ P)
    (h : LetterMatching i w (activePrefix p i w) P)
    (hF : F = unpaired (activePrefix p i w) P) :
    outsideCount μ F w = (fixedAttacks μ w (activePrefix p i w) F).card +
      (F.filter (IsMiddle μ P)).card := by
  have hs : F ⊆ activePrefix p i w := hF ▸ unpaired_subset _ _
  rw [outsideCount,inversionCount_split _ _ hs,mixed_card hm hp h hF,Nat.add_sub_cancel]

end LeanSF.QtKostka
