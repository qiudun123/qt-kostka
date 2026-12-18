module

public import Papers.QtKostka.SurvivingWords

/-!
# Two support bounds for surviving unsigned words

The first bound uses distinct letters within a row. Send the small
letters to the initial columns, keeping a short row where it is. The
second bound follows by including positions in the initial rows.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField SignedAlphabet
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ ρ : Nat.Partition n} {k : ℕ} {w : Fin n → Fin k} {u v x : Fin n}

/-- An initial segment of the content counts exactly the small letters. -/
theorem rowVector_prefix {w : Fin n → Fin n} (hw : HasContent (rowVector ρ) w)
    (r : ℕ) (hr : r ≤ n) :
    partitionRowPrefix ρ r = (Finset.univ.filter fun j => (w j).val < r).card := by
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := fun j => (w j).val)
    (t := Finset.range r) (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2),
    partitionRowPrefix]
  apply Finset.sum_congr rfl
  intro a ha
  have har := Finset.mem_range.mp ha
  let b : Fin n := ⟨a,har.trans_le hr⟩
  change _ = rowVector ρ b
  rw [← hw b, Finset.filter_filter]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j _
  rw [Fin.ext_iff]
  exact and_iff_right_of_imp (fun h => lt_of_eq_of_lt h har)

/-- Row restrictions imply the bound for the t alphabet. -/
theorem row_le_dominance {w : Fin n → Fin n} (hw : HasContent (rowVector ρ) w)
    (h : ∀ j, rowAt μ j ≤ (w j).val) : partitionDominanceLE ρ μ := by
  rw [partitionDominanceLE_iff_bounded]
  intro r hr
  rw [rowVector_prefix hw r (hr.trans (max_le (partitionLength_le_degree ρ)
    (partitionLength_le_degree μ))), partitionRowPrefix_card]
  apply Finset.card_le_card_of_injOn (fun j => (reading μ j).val)
  · exact fun j hj => Finset.mem_filter.mpr ⟨(reading μ j).property,
      (h j).trans_lt (Finset.mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ he => (reading μ).injective (Subtype.ext he)

/-- Distinct letters on each row imply the bound for the q alphabet. -/
theorem row_distinct_dominance {w : Fin n → Fin n} (hw : HasContent (rowVector ρ) w)
    (h : ∀ i j, rowAt μ i = rowAt μ j → w i = w j → i = j) :
    partitionDominanceLE ρ μ.conjugate := by
  rw [partitionDominanceLE_iff_bounded]
  intro r hr
  rw [rowVector_prefix hw r (hr.trans (max_le (partitionLength_le_degree ρ)
    (partitionLength_le_degree μ.conjugate))), partitionConjugatePrefix_card]
  let len := (YoungDiagram.ofPartition μ).rowLen
  let f := fun i => (rowAt μ i, if r ≤ len (rowAt μ i) then (w i).val else colAt μ i)
  apply Finset.card_le_card_of_injOn f
  · intro j hj
    have ha := (Finset.mem_filter.mp hj).2
    have hb : colAt μ j < len (rowAt μ j) := YoungDiagram.mem_iff_lt_rowLen.mp (reading μ j).property
    apply Finset.mem_filter.mpr
    change f j ∈ YoungDiagram.ofPartition μ ∧ (f j).2 < r
    rw [YoungDiagram.mem_iff_lt_rowLen]
    dsimp only [f, len]
    unfold len at hb
    split <;> omega
  · intro i _ j _ he
    have h₁ := congrArg Prod.fst he
    change rowAt μ i = rowAt μ j at h₁
    have h₂ := congrArg Prod.snd he
    dsimp only [f] at h₂
    rw [h₁] at h₂
    split at h₂
    · exact h i j h₁ (Fin.ext h₂)
    · exact index_ext h₁ h₂

end LeanSF.QtKostka
