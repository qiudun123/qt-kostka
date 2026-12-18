module

public import Papers.QtKostka.NeighborOrder

/-!
# Sorting a finite word family by adjacent interchanges

Take the earliest right endpoint of an inversion and its predecessor.
This is an adjacent inversion. The set of inverted ordered pairs strictly
decreases at every swap and no new pair is introduced.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {W D E : Type*} [Fintype W] [LinearOrder D] [LinearOrder E]
  {k : W → D} {j : W → E} {v w : W}

/-- Pairs in the order k whose target order j is reversed. -/
def orderInversions (k : W → D) (j : W → E) : Finset (W × W) :=
  Finset.univ.filter fun p => k p.1 < k p.2 ∧ j p.2 < j p.1

/-- Membership records both strict inequalities. -/
theorem mem_orderInversions :
    (v, w) ∈ orderInversions k j ↔ k v < k w ∧ j w < j v := by
  simp [orderInversions]

/-- In the absence of inversions the two strict comparisons coincide. -/
theorem same_order_of_no_inversions (hk : Function.Injective k) (hj : Function.Injective j)
    (h : orderInversions k j = ∅) (v w : W) : k v < k w ↔ j v < j w := by
  have ho (a b : W) (ha : k a < k b) : ¬ j b < j a := by
    intro hb
    have hm := mem_orderInversions.mpr ⟨ha, hb⟩
    rw [h] at hm
    exact Finset.notMem_empty _ hm
  constructor
  · intro hv
    exact lt_of_le_of_ne (le_of_not_gt (ho v w hv))
      (hj.ne fun e => hv.ne (congrArg _ e))
  · intro hv
    exact lt_of_le_of_ne (le_of_not_gt fun hl => ho w v hl hv)
      (hk.ne fun e => hv.ne (congrArg _ e))

/-- A nonempty set of inversions contains a pair adjacent in the current list. -/
theorem exists_neighbor_inversion (hk : Function.Injective k)
    (h : (orderInversions k j).Nonempty) :
    ∃ v w, KeyNeighbors k v w ∧ (v, w) ∈ orderInversions k j := by
  obtain ⟨⟨a, w⟩, haw, hmin⟩ := Finset.exists_min_image (orderInversions k j)
    (fun p => k p.2) h
  obtain ⟨ha, hjw⟩ := mem_orderInversions.mp haw
  let s := Finset.univ.filter fun u => k u < k w
  have has : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image s k ⟨a, has⟩
  have hvw : k v < k w := (Finset.mem_filter.mp hv).2
  refine ⟨v, w, ⟨hvw, fun u hu => hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩,
    mem_orderInversions.mpr ⟨hvw, ?_⟩⟩
  rcases (hmax a has).eq_or_lt with e | hl
  · rwa [← hk e]
  · have hle : j a ≤ j v := by
      apply le_of_not_gt
      intro h'
      exact hvw.not_ge (hmin (a, v) (mem_orderInversions.mpr ⟨hl, h'⟩))
    exact hjw.trans_le hle

variable [DecidableEq W]

/-- An adjacent interchange eliminates the chosen inversion and introduces none. -/
theorem orderInversions_swap (hk : Function.Injective k) (h : KeyNeighbors k v w)
    (hr : j w < j v) :
    orderInversions (swapKey k v w) j ⊂ orderInversions k j := by
  constructor
  · rintro ⟨a, b⟩ hab
    obtain ⟨h1, h2⟩ := mem_orderInversions.mp hab
    rcases (h.swap_iff hk a b).mp h1 with ⟨rfl, rfl⟩ | ⟨hk', _⟩
    · exact (hr.not_ge h2.le).elim
    · exact mem_orderInversions.mpr ⟨hk', h2⟩
  · intro he
    have hvw := he (mem_orderInversions.mpr ⟨h.1, hr⟩)
    exact h.swap_lt.not_ge (mem_orderInversions.mp hvw).1.le

/-- Any property preserved on interchanging inverted original pairs can be
transported all the way to the target order. No pair is interchanged twice. -/
theorem sort_by_neighbors (k₀ : W → D) (j : W → E) (hk₀ : Function.Injective k₀)
    (hj : Function.Injective j) (P : (W → D) → Prop) (hp : P k₀)
    (step : ∀ (k : W → D) (v w : W), Function.Injective k → KeyNeighbors k v w →
      k₀ v < k₀ w → j w < j v → P k → P (swapKey k v w)) :
    ∃ k, P k ∧ ∀ v w, k v < k w ↔ j v < j w := by
  suffices aux : ∀ m : ℕ, ∀ k : W → D, (orderInversions k j).card = m →
      orderInversions k j ⊆ orderInversions k₀ j → Function.Injective k → P k →
        ∃ q, P q ∧ ∀ v w, q v < q w ↔ j v < j w from
    aux _ k₀ rfl (Finset.Subset.refl _) hk₀ hp
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k he hs hk hpk
    rcases (orderInversions k j).eq_empty_or_nonempty with hem | hne
    · exact ⟨k, hpk, same_order_of_no_inversions hk hj hem⟩
    obtain ⟨v, w, h, hr⟩ := exists_neighbor_inversion hk hne
    obtain ⟨h0, h1⟩ := mem_orderInversions.mp (hs hr)
    have hsub := orderInversions_swap hk h h1
    exact ih _ ((Finset.card_lt_card hsub).trans_eq he) _ rfl
      (fun _ h' => hs (hsub.1 h')) (swapKey_injective hk v w) (step k v w hk h h0 h1 hpk)

end LeanSF.QtKostka
