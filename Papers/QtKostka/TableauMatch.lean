module

public import Papers.QtKostka.MatchSublist

/-!
# Disjoint union of the two-stage matchings

Take the union over all degrees and descent sets. Each object occurs
in one fiber and exactly one stage of its matching. Keep the order
comparison as well as the statistic identities.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ} {d : ℕ} {D : Finset (Fin n)}

/-- Preferred shapes are sent precisely to the preferred words. -/
theorem matchLevel_preferred (hα : IsWeakComposition n α) (p : PairLevel μ α d D) :
    PreferredWord μ (matchLevel μ hα d D p).val ↔ PreferredPair p.val := by
  by_cases hp : PreferredPair p.val
  · rw [matchLevel_first hα p hp]
    exact iff_of_true (matchSublist (firstLevel_card μ α d D) ⟨p,hp⟩).property hp
  · rw [matchLevel_last hα p hp]
    exact iff_of_false (matchSublist (lastLevel_card μ hα d D) ⟨p,hp⟩).property hp

/-- The order comparison holds on both stages of a fiber. -/
theorem matchLevel_lt (hα : IsWeakComposition n α) (p q : PairLevel μ α d D)
    (hg : PreferredPair p.val ↔ PreferredPair q.val) :
    fillingKey μ (standardize (matchLevel μ hα d D p).val.val) <
      fillingKey μ (standardize (matchLevel μ hα d D q).val.val) ↔
      pairKey p.val < pairKey q.val := by
  by_cases hp : PreferredPair p.val
  · rw [matchLevel_first hα p hp, matchLevel_first hα q (hg.mp hp)]
    exact matchSublist_lt (firstLevel_card μ α d D) _ _
  · rw [matchLevel_last hα p hp, matchLevel_last hα q (mt hg.mpr hp)]
    exact matchSublist_lt (lastLevel_card μ hα d D) _ _

/-- Match all tableaux with words by the disjoint union in (12). -/
noncomputable def tableauMatch (μ : Nat.Partition n) (hα : IsWeakComposition n α) :
    TableauPairs n α ≃ ContentWords n α :=
  (Equiv.sigmaFiberEquiv (pairStat (α := α) μ)).symm.trans
    ((Equiv.sigmaCongrRight (fun s : ℕ × Finset (Fin n) =>
      matchLevel μ hα s.1 s.2)).trans (Equiv.sigmaFiberEquiv (wordStat μ)))

/-- Evaluation at any specified level. -/
theorem tableauMatch_apply (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (p : TableauPairs n α) (hp : pairStat μ p = (d,D)) :
    tableauMatch μ hα p = (matchLevel μ hα d D ⟨p,hp⟩).val := by
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  rfl

/-- The disjoint union preserves the full pair of statistics. -/
theorem tableauMatch_stat (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (p : TableauPairs n α) : wordStat μ (tableauMatch μ hα p) = pairStat μ p :=
  (matchLevel μ hα (cocharge p.2.2) (tableauD μ p.2.2) ⟨p,rfl⟩).property

/-- For partition contents with arbitrary trailing zeros, the first step is onto the odd words. -/
theorem tableauMatch_preferred (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (p : TableauPairs n α) :
    PreferredWord μ (tableauMatch μ hα p) ↔ PreferredPair p :=
  matchLevel_preferred hα (μ := μ) (d := cocharge p.2.2) (D := tableauD μ p.2.2) ⟨p,rfl⟩

/-- Each matching is increasing on its own list. -/
theorem tableauMatch_lt (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (p q : TableauPairs n α) (hs : pairStat μ p = pairStat μ q)
    (hg : PreferredPair p ↔ PreferredPair q) :
    fillingKey μ (standardize (tableauMatch μ hα p).val) <
      fillingKey μ (standardize (tableauMatch μ hα q).val) ↔ pairKey p < pairKey q := by
  let d := cocharge q.2.2
  let D := tableauD μ q.2.2
  rw [tableauMatch_apply μ hα p (d := d) (D := D) hs,
    tableauMatch_apply μ hα q (d := d) (D := D) rfl]
  exact matchLevel_lt hα _ _ hg

end LeanSF.QtKostka
