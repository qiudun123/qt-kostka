module

public import Mathlib.Data.Multiset.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-! The sum of at most k selected natural entries is bounded by the first k entries of the decreasing sort. -/

@[expose] public section

namespace LeanSF

theorem list_sum_le_take_sum_of_sublist (l t : List ℕ) (hl : l.Pairwise (· ≥ ·))
    (ht : t.Sublist l) (k : ℕ) (hk : t.length ≤ k) : t.sum ≤ (l.take k).sum := by
  induction l generalizing t k with
  | nil =>
    have h : t = [] := List.sublist_nil.mp ht
    subst t
    simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hl
    cases k with
    | zero =>
      have h : t = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
      subst t
      simp
    | succ k =>
      cases ht with
      | cons _ ht =>
        cases t with
        | nil => simp
        | cons b t =>
          have hb : b ≤ a := ha b (ht.subset List.mem_cons_self)
          have htail : t.Sublist l := (List.sublist_cons_self b t).trans ht
          have hs := ih t hl htail k (by simpa only [List.length_cons] using Nat.le_of_succ_le_succ hk)
          simpa only [List.take_succ_cons, List.sum_cons] using Nat.add_le_add hb hs
      | cons_cons _ ht =>
        have hs := ih _ hl ht k (Nat.le_of_succ_le_succ hk)
        simpa only [List.take_succ_cons, List.sum_cons] using Nat.add_le_add_left hs a

theorem multiset_sum_le_take_sort_sum (s t : Multiset ℕ) (ht : t ≤ s) (k : ℕ) (hk : t.card ≤ k) :
    t.sum ≤ ((s.sort (· ≥ ·)).take k).sum := by
  have hp : List.Subperm (t.sort (· ≥ ·)) (s.sort (· ≥ ·)) := Multiset.coe_le.mp
    (by simpa only [Multiset.sort_eq] using ht)
  have hs := List.sublist_of_subperm_of_pairwise hp (Multiset.pairwise_sort t (· ≥ ·))
    (Multiset.pairwise_sort s (· ≥ ·))
  have h := list_sum_le_take_sum_of_sublist (s.sort (· ≥ ·)) (t.sort (· ≥ ·))
    (Multiset.pairwise_sort s (· ≥ ·)) hs k (by simpa only [Multiset.length_sort] using hk)
  simpa only [← Multiset.sum_coe, Multiset.sort_eq] using h

end LeanSF
