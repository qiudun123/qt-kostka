module

public import Papers.QtKostka.SegmentValue
public import Papers.QtKostka.DescentOrder

/-!
# The replacement runs for a smaller descent set

At the first missing descent i we remove the cut. Above it the old cuts
remain. All edges with upper index greater than i are cut. The increasing
lower-neighbor map gives exactly the three runs prescribed in Lemma A.10.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {μ : Nat.Partition n} {D E : Finset (Fin n)} {i j k : Fin n}

/-- Retain all old cuts before i, join across i, and cut every subsequent edge.
Membership of bottom boxes has no effect, since no edge starts there. -/
def replacementCuts (D : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun m => (m < i ∧ m ∈ D) ∨ i < m

/-- The precise rule for every potential cut. -/
theorem mem_replacementCuts :
    j ∈ replacementCuts D i ↔ (j < i ∧ j ∈ D) ∨ i < j := by
  simp [replacementCuts]

/-- The smaller descent set is contained in the augmented set of cuts. -/
theorem subset_replacementCuts (he : ∀ m, m < i → (m ∈ E ↔ m ∈ D)) (hi : i ∉ E) :
    E ⊆ replacementCuts D i := by
  intro m hm
  rw [mem_replacementCuts]
  rcases lt_trichotomy m i with h | rfl | h
  · exact .inl ⟨h, (he m h).mp hm⟩
  · exact (hi hm).elim
  · exact .inr h

/-- Every edge wholly above p has its upper index strictly before i. -/
theorem lt_of_lower_lt (hi : i ∈ descentDomain μ) (hj : j ∈ descentDomain μ)
    (h : lower μ j < lower μ i) : j < i := by
  rcases lt_trichotomy j i with hl | rfl | hg
  · exact hl
  · exact (lt_irrefl _ h).elim
  · exact (h.not_ge (lower_strict hi hj hg).le).elim

/-- Two cut sets agreeing on all preceding edges give the same top. -/
theorem segmentTop_of_cuts_agree
    (ha : ∀ e, colAt μ e = colAt μ j → e < j → (e ∈ D ↔ e ∈ E)) :
    segmentTop μ D j = segmentTop μ E j := by
  have h (A B : Finset (Fin n))
      (hab : ∀ e, colAt μ e = colAt μ j → e < j → e ∈ A → e ∈ B) :
      segmentTop μ A j ≤ segmentTop μ B j := by
    have ht := uncut_top μ B j
    apply Uncut.top_le
    exact ⟨ht.1, ht.2.1, fun e hc hl hu he =>
      ht.2.2 e hc hl hu (hab e (hc.trans ht.2.1) hu he)⟩
  exact le_antisymm (h D E fun e hc hl => (ha e hc hl).mp)
    (h E D fun e hc hl => (ha e hc hl).mpr)

/-- For q before p, the old letter is retained. -/
theorem replacement_before (hi : i ∈ descentDomain μ) (h : j < lower μ i) :
    segmentTop μ (replacementCuts D i) j = segmentTop μ D j := by
  apply segmentTop_of_cuts_agree
  intro e hc hl
  have he := lt_of_lower_lt hi (domain_of_col hl hc) ((lower_le_of_col hl hc).trans_lt h)
  simp [mem_replacementCuts, he, he.not_gt]

/-- At p the letter is the old top of i. -/
theorem replacement_at (hi : i ∈ descentDomain μ) :
    segmentTop μ (replacementCuts D i) (lower μ i) = segmentTop μ D i := by
  have hn : i ∉ replacementCuts D i := by simp [mem_replacementCuts]
  rw [← (top_lower_eq_iff hi).mpr hn, replacement_before hi (lt_lower hi)]

/-- Every cell after p is a singleton run. -/
theorem replacement_after (hi : i ∈ descentDomain μ) (h : lower μ i < j) :
    segmentTop μ (replacementCuts D i) j = j := by
  suffices aux : ∀ q, lower μ i < q → segmentTop μ (replacementCuts D i) q = q from aux j h
  intro q
  apply segment_induction μ (replacementCuts D i) _ _ q
  · exact fun k hk _ => hk
  · intro k hk hn _ hl
    exact (hn (mem_replacementCuts.mpr (.inr (lt_of_lower_lt hk hi hl)))).elim

/-- The cut description gives exactly the piecewise letter ℓ_q used by the manuscript. -/
theorem replacement_letter (hi : i ∈ descentDomain μ) (D : Finset (Fin n)) (j : Fin n) :
    segmentTop μ (replacementCuts D i) j =
      if j < lower μ i then segmentTop μ D j
      else if j = lower μ i then segmentTop μ D i else j := by
  rcases lt_trichotomy j (lower μ i) with h | rfl | h
  · rw [replacement_before hi h, ite_eq_left h]
  · simp [replacement_at hi]
  · rw [replacement_after hi h, ite_eq_right h.not_gt, ite_eq_right h.ne.symm]

end LeanSF.QtKostka
