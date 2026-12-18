module

public import Papers.QtKostka.TableauProjectors

/-!
# Connectivity by standard exchanges

Sort the labels of one tableau into the order of another. At any
inverted consecutive pair the boxes must be incomparable, since
both tableaux are increasing along each row and column.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {T S : StandardWord n} {i : Fin (n-1)}

/-- An inverted pair relative to any other standard tableau can be exchanged. -/
theorem standard_swap_inversion (h : TableauStandard lam T) (hs : TableauStandard lam S)
    (hl : S (T.symm (largeLetter i)) < S (T.symm (smallLetter i))) :
    TableauStandard lam (adjacentWord i T) := by
  constructor
  · by_contra hn
    obtain ⟨hr,hc⟩ := h.1.broken hn
    exact hl.not_gt (hs.1 hr (by omega))
  · by_contra hn
    obtain ⟨hr,hc⟩ := h.2.broken hn
    exact hl.not_gt (hs.2 (by omega) hc)

/-- One permitted move strictly decreases the number of inversions relative to the target. -/
theorem tableau_path_step (x y : SYT lam) (hne : x ≠ y) :
    ∃ i : Fin (n-1), ∃ z : SYT lam, adjacentWord i x.val = z.val ∧
      (orderInversions z.val y.val).card < (orderInversions x.val y.val).card := by
  have hn : (orderInversions x.val y.val).Nonempty := by
    rcases (orderInversions x.val y.val).eq_empty_or_nonempty with he | he
    · exact (hne (Subtype.ext (standardWord_ext
        (same_order_of_no_inversions x.val.injective y.val.injective he)))).elim
    exact he
  obtain ⟨a,b,hk,ha⟩ := exists_neighbor_inversion x.val.injective hn
  have hb := (mem_orderInversions.mp ha).2
  obtain ⟨i,hi,hj⟩ := simple_of_neighbors hk
  have hm : TableauStandard lam (adjacentWord i x.val) := by
    apply standard_swap_inversion x.property y.property
    rwa [← hi, ← hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have he : ⇑(adjacentWord i x.val) = swapKey x.val a b := by
    funext j
    change Equiv.swap (smallLetter i) (largeLetter i) (x.val j) = x.val (Equiv.swap a b j)
    rw [← hi, ← hj, x.val.injective.map_swap]
  refine ⟨i,⟨_,hm⟩,rfl,?_⟩
  change (orderInversions (adjacentWord i x.val) y.val).card < _
  rw [he]
  exact Finset.card_lt_card (orderInversions_swap x.val.injective hk hb)

/-- To propagate a fact from y, it suffices to propagate it across every permitted exchange. -/
theorem tableau_path_induction (y : SYT lam) {P : SYT lam → Prop} (hy : P y)
    (step : ∀ x z : SYT lam, ∀ i, adjacentWord i x.val = z.val → P z → P x)
    (x : SYT lam) : P x := by
  generalize he : (orderInversions x.val y.val).card = m
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_cases hx : x = y
    · exact hx.symm ▸ hy
    obtain ⟨i,z,hi,hl⟩ := tableau_path_step x y hx
    exact step x z i hi (ih _ (hl.trans_eq he) z rfl)

end LeanSF.QtKostka
