module

public import Papers.QtKostka.SmallCases1
public import Papers.QtKostka.SmallCases2
public import Papers.QtKostka.SmallCases3
public import Papers.QtKostka.SmallCases4
public import Papers.QtKostka.SmallCases5

/-!
# The finite assertion of the supplementary Yamanouchi comparison

The conclusion is equality of the two sets of words. This is
stronger than equality of the two generating functions in the same
range. The proof also allows the empty diagram.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- Odd words are precisely the suffix words for all diagrams in the stated finite range. -/
theorem small_odd_set (lam μ : Nat.Partition n) (hn : n ≤ 5) (hm : width μ ≤ 2) :
    oddWords lam μ = suffixWords lam := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · apply suffix_eq_of_mixed hm
    intro v u _ hu
    exact (hu (fun p => Fin.elim0 p)).elim
  · exact suffixSize1 lam μ hm
  · exact suffixSize2 lam μ hm
  · exact suffixSize3 lam μ hm
  · exact suffixSize4 lam μ hm
  · exact suffixSize5 lam μ hm

/-- The equivalent test of the supplementary Yamanouchi comparison, applied to an individual filling. -/
theorem small_odd_iff (μ : Nat.Partition n) (hn : n ≤ 5) (hm : width μ ≤ 2)
    (w : OutputWord lam) : OddFilling μ w ↔ Yamanouchi w.val := by
  have h := Finset.ext_iff.mp (small_odd_set lam μ hn hm) w
  simpa only [oddWords,suffixWords,Finset.mem_filter,Finset.mem_univ,true_and] using h

end LeanSF.QtKostka
