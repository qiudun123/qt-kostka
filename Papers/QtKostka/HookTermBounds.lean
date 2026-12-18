module

public import Papers.QtKostka.HookCounts
public import Papers.QtKostka.ExchangeWeight
public import Papers.QtKostka.ForcedLast

/-!
# The bounds and color counts for the four selected columns

Apply the general conservation theorem before evaluating the two
nonempty contributions. The two residue triples are separately
invariant, and the displayed counts are ordinary natural numbers.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- Each of the two triples is closed in both directions under the shift. -/
theorem hook_triples (c : Color 4) :
    ((shiftedColor c).val ∈ ({1,4,7} : Finset ℕ) ↔ c.val ∈ ({1,4,7} : Finset ℕ)) ∧
    ((shiftedColor c).val ∈ ({2,5,8} : Finset ℕ) ↔ c.val ∈ ({2,5,8} : Finset ℕ)) := by
  revert c
  decide

/-- The upper words give exactly eight residues in increasing order after sorting. -/
theorem upperEight_ordered (i : Fin 4) :
    (sortedEight i).length = 8 ∧ (sortedEight i).Pairwise (· ≤ ·) := by
  revert i
  decide

/-- A retained term of the target row forces the entire chain of inequalities
to be equality, including the index of the originating column. -/
theorem hook_weight_constraint {j : Fin 4} {p : ColoredTerm 4}
    (hp : p ∈ columnTerms (hookColumn j)) (hd : BlockDistinct (partitionRow shape31) p.1) :
    p.1 0 + p.1 1 + p.1 2 = 3 ∧ exponentSum p.1 = exponentSum (hookDigits j) ∧
    exponentSum (hookDigits j) = 3 ∧ p.1 3 = 0 ∧
    ({p.1 0,p.1 1,p.1 2} : Finset ℕ) = {0,1,2} ∧ (j = 2 ∨ j = 3) := by
  have h : exponentSum p.1 = exponentSum (hookDigits j) := (columnTerms_weight hp).symm
  have hc := (hookColumn_cost j).1
  change exponentSum (hookDigits j) = _ at hc
  have ht : exponentSum p.1 ≤ 3 := h.trans_le (hc.trans_le ((by decide : ∀ i : Fin 4, ![2,2,3,3] i ≤ (3 : ℕ)) j))
  obtain ⟨he,hw,hz,hs⟩ := hook_three_digits _ hd ht
  have hj : ![2,2,3,3] j = (3 : ℕ) := hc.symm.trans (h.symm.trans hw)
  exact ⟨he,h,h.symm.trans hw,hz,hs,
    (by decide : ∀ a : Fin 4, ![2,2,3,3] a = (3 : ℕ) → a = 2 ∨ a = 3) j hj⟩

/-- The terms starting with 11 cannot recover, since the last
exchange leaves both initial entries unchanged. -/
theorem hook_first_two {p r : ColoredTerm 4} (h : r ∈ exchangeOutputs 2 p) :
    r.1 0 = p.1 0 ∧ r.1 1 = p.1 1 := by
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨rfl,rfl⟩
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
  simp only [exchangeChoices, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl <;> exact ⟨rfl,rfl⟩

/-- In the 0210 column, colors one, two and three occur once, four
times and four times in the actual list of retained pairs. -/
theorem hook_color_counts :
    (((columnTerms (hookColumn 2)).filter keepHook).map Prod.snd).Perm
      ([1,2,2,2,2,3,3,3,3].map (colorOf 4)) := by
  apply ((keptPairs_perm 2).map Prod.snd).trans
  change (kept0210.map Prod.snd).Perm _
  rw [show kept0210.map Prod.snd = [2,3,1,2,2,3,3,2,3].map (colorOf 4) from rfl]
  apply List.Perm.map
  exact List.perm_iff_count.mpr fun a => by
    by_cases h : a = 1
    · subst a; decide
    by_cases h' : a = 2
    · subst a; decide
    by_cases h'' : a = 3
    · subst a; decide
    simp [Ne.symm h, Ne.symm h', Ne.symm h'']

/-- The displayed arithmetic before reducing the selected entries modulo two. -/
theorem hook_count_arithmetic :
    incidence shape31 squareShape (.inl (hookOutput 0),zeroColor 4) (hookColumn 2) =
      1 * 1 + 4 * 2 + 4 * 1 ∧
    (∑ C ∈ hookWitness, incidence shape31 squareShape (.inl (hookOutput 0),zeroColor 4) C) = 25 := by
  rw [hookOutput_count, hookOutput_sum]
  decide

end LeanSF.QtKostka
