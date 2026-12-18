module

public import Papers.QtKostka.PairKey

/-!
# Matching equal ranks within each of the two lists

For a fixed content and two statistics, match a sublist of pairs
to a sublist of words by taking equal indices in the respective
orders. Use this twice, on the preferred and remaining sublists.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ} {d : ℕ} {D : Finset (Fin n)}

variable {P : PairLevel μ α d D → Prop} {Q : WordLevel μ α d D → Prop}
  [DecidablePred P] [DecidablePred Q]

/-- Lift the reading keys directly to the selected pairs. -/
noncomputable abbrev selectedPairOrder (p : PairLevel μ α d D → Prop) :
    LinearOrder {x // p x} :=
  LinearOrder.lift' (fun x => pairKey x.val.val)
    (((pairKey_injective n α).comp Subtype.val_injective).comp Subtype.val_injective)

/-- Lift the word keys directly to the selected words. -/
noncomputable abbrev selectedWordOrder (p : WordLevel μ α d D → Prop) :
    LinearOrder {x // p x} :=
  LinearOrder.lift' (fun x => fillingKey μ (standardize x.val.val.val))
    ((((fillingKey_injective μ).comp (standardize_injective n α)).comp
      Subtype.val_injective).comp Subtype.val_injective)

/-- Index in the selected list of pairs. -/
noncomputable def selectedPairIndex {m : ℕ} (h : Fintype.card {p // P p} = m) :
    {p // P p} ≃ Fin m :=
  (@Fintype.orderIsoFinOfCardEq {p // P p} (selectedPairOrder P) _ _ h).toEquiv.symm

/-- Pair indices have the prescribed increasing order. -/
theorem selectedPairIndex_lt {m : ℕ} (h : Fintype.card {p // P p} = m) (x y : {p // P p}) :
    selectedPairIndex h x < selectedPairIndex h y ↔ pairKey x.val.val < pairKey y.val.val := by
  let e := @Fintype.orderIsoFinOfCardEq {p // P p} (selectedPairOrder P) _ _ h
  exact @OrderIso.lt_iff_lt _ _ (selectedPairOrder P).toPartialOrder.toPreorder _ (RelIso.symm e) x y

/-- Index in the selected list of words. -/
noncomputable def selectedWordIndex (Q : WordLevel μ α d D → Prop) [DecidablePred Q] :
    {w // Q w} ≃ Fin (Fintype.card {w // Q w}) :=
  (@Fintype.orderIsoFinOfCardEq {w // Q w} (selectedWordOrder Q) _ _ rfl).toEquiv.symm

/-- Word indices have the prescribed increasing order. -/
theorem selectedWordIndex_lt (x y : {w // Q w}) :
    selectedWordIndex Q x < selectedWordIndex Q y ↔
      fillingKey μ (standardize x.val.val.val) < fillingKey μ (standardize y.val.val.val) := by
  let e := @Fintype.orderIsoFinOfCardEq {w // Q w} (selectedWordOrder Q) _ _ rfl
  exact @OrderIso.lt_iff_lt _ _ (selectedWordOrder Q).toPartialOrder.toPreorder _ (RelIso.symm e) x y

/-- Match the two selected sublists in order. -/
noncomputable def matchSublist
    (h : Fintype.card {p // P p} = Fintype.card {w // Q w}) :
    {p // P p} ≃ {w // Q w} :=
  (selectedPairIndex h).trans (selectedWordIndex Q).symm

/-- The index comparison reproduces both orders on these sublists. -/
theorem matchSublist_lt (h : Fintype.card {p // P p} = Fintype.card {w // Q w})
    (x y : {p // P p}) :
    fillingKey μ (standardize (matchSublist h x).val.val.val) <
      fillingKey μ (standardize (matchSublist h y).val.val.val) ↔
      pairKey x.val.val < pairKey y.val.val := by
  rw [← selectedWordIndex_lt (matchSublist h x) (matchSublist h y), matchSublist,
    Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    selectedPairIndex_lt]

/-- Match the preferred lists first, and the complements separately. -/
noncomputable def matchLevel (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (d : ℕ) (D : Finset (Fin n)) : PairLevel μ α d D ≃ WordLevel μ α d D :=
  (Equiv.sumCompl (fun p : PairLevel μ α d D => PreferredPair p.val)).symm.trans
    ((Equiv.sumCongr (matchSublist (firstLevel_card μ α d D))
      (matchSublist (lastLevel_card μ hα d D))).trans
        (Equiv.sumCompl (fun w : WordLevel μ α d D => PreferredWord μ w.val)))

/-- The first matching is used exactly when the pair is preferred. -/
theorem matchLevel_first (hα : IsWeakComposition n α) (p : PairLevel μ α d D)
    (hp : PreferredPair p.val) :
    matchLevel μ hα d D p =
      (matchSublist (firstLevel_card μ α d D) ⟨p,hp⟩).val := by
  unfold matchLevel
  rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos
    (p := fun p : PairLevel μ α d D => PreferredPair p.val) (a := p) hp]
  rfl

/-- After removal, all other pairs are matched by rank on the complement. -/
theorem matchLevel_last (hα : IsWeakComposition n α) (p : PairLevel μ α d D)
    (hp : ¬PreferredPair p.val) :
    matchLevel μ hα d D p =
      (matchSublist (lastLevel_card μ hα d D) ⟨p,hp⟩).val := by
  unfold matchLevel
  rw [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg
    (p := fun p : PairLevel μ α d D => PreferredPair p.val) (a := p) hp]
  rfl

end LeanSF.QtKostka
