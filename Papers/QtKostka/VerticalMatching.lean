module

public import Papers.QtKostka.MatchingCounts

/-!
# Matching the selected vertical descents

Select any subset of the descent positions. The selected vertical
pairs with both endpoints in the active prefix are disjoint.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k} {D V : Finset (Fin n)} {e : Fin n × Fin n} {a b : Fin n}

/-- The only possible strict inversion on two active positions. -/
theorem active_inversion (ha : a ∈ activePrefix p i w) (hb : b ∈ activePrefix p i w)
    (he : w b < w a) : w a = right i ∧ w b = left i := by
  have h₁ := active_bounds ha
  have h₂ := active_bounds hb
  have hstep : (right i).val = (left i).val + 1 := rfl
  omega

/-- Selected vertical pairs internal to V. -/
noncomputable def chosenVertical (μ : Nat.Partition n) (D V : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  (D.filter fun a => a ∈ V ∧ lower μ a ∈ V).image (fun a => (a,lower μ a))

/-- Membership names the top and its actual lower neighbor. -/
theorem mem_chosenVertical :
    e ∈ chosenVertical μ D V ↔ e.1 ∈ D ∧ e.1 ∈ V ∧ e.2 ∈ V ∧ lower μ e.1 = e.2 := by
  rcases e with ⟨u,v⟩
  simp [chosenVertical]
  grind

/-- No common endpoints among the chosen vertical pairs. -/
theorem vertical_matching (h : D ⊆ descents μ w) (p : Fin n) (i : Fin (k-1)) :
    LetterMatching i w (activePrefix p i w) (chosenVertical μ D (activePrefix p i w)) := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨hd,ha,hb,hl⟩ := mem_chosenVertical.mp he
    exact ⟨ha,hb,active_inversion ha hb (hl ▸ (Finset.mem_filter.mp (h hd)).2)⟩
  · intro e he f hf heq
    have ha := (mem_chosenVertical.mp he).2.2.2
    have hb := (mem_chosenVertical.mp hf).2.2.2
    exact Prod.ext heq (ha.symm.trans ((congrArg (lower μ) heq).trans hb))
  · intro e he f hf heq
    obtain ⟨hd,_,_,ha⟩ := mem_chosenVertical.mp he
    obtain ⟨hd',_,_,hb⟩ := mem_chosenVertical.mp hf
    exact Prod.ext (lower_injective (Finset.mem_filter.mp (h hd)).1
      (Finset.mem_filter.mp (h hd')).1 (ha.trans (heq.trans hb.symm))) heq

/-- Changing the free positions does not lose any required descents. -/
theorem vertical_preserved (hm : width μ ≤ 2) (hf : FinalFailure p i w)
    (h : D ⊆ descents μ w) (hv : Recolors p i w v)
    (fix : ∀ a, a ∉ unpaired (activePrefix p i w) (chosenVertical μ D (activePrefix p i w)) →
      v a = w a) : D ⊆ descents μ v := by
  intro a ha
  obtain ⟨ht,he⟩ := Finset.mem_filter.mp (h ha)
  refine Finset.mem_filter.mpr ⟨ht,?_⟩
  by_cases hi : a ∈ activePrefix p i w ∧ lower μ a ∈ activePrefix p i w
  · have hp : (a,lower μ a) ∈ chosenVertical μ D (activePrefix p i w) :=
      mem_chosenVertical.mpr ⟨ha,hi.1,hi.2,rfl⟩
    obtain ⟨h₁,h₂⟩ := paired_not_free hp (activePrefix p i w)
    exact (fix _ h₂).trans_lt (he.trans_eq (fix _ h₁).symm)
  · exact (hv.comparison (μ := μ) hf (lt_lower ht)
      (by rw [rectangleNumber_lower ht]; omega) hi).mpr he

end LeanSF.QtKostka
