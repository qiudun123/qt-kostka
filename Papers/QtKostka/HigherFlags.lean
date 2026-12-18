module

public import Papers.QtKostka.FlagRange

/-!
# Higher descent sets

These assertions hold for the actual incidence matrix and both original
polynomials, for all integer cutoffs and including empty descent fibers.
-/

@[expose] public section

namespace LeanSF.QtKostka

/-- Lemma 5.10, including the simultaneous range after imposing the higher flags. -/
def HigherFlagLemma : Prop :=
  ∀ (n : ℕ) (lam μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ),
    (∀ S ⊆ lowColumns lam s, HigherFlags μ D S ↔
      ∀ T : StandardWord n, descentKey D < descentKey (descents μ T) →
        lowerValues μ S T = 0 ∧ upperValues μ S T = 0) ∧
    ∀ f g : DescentFiber μ D → ColorField n,
      (∃ S ⊆ lowColumns lam s, HigherFlags μ D S ∧
        lowerRestriction μ D S = f ∧ upperRestriction μ D S = g) ↔
      f ∈ lastSpace μ (s-1) D ∧ g ∈ invariantLast μ s D (partitionRow lam.conjugate)

/-- Both parts follow from refinement extrema, the block basis and joint color choice. -/
theorem higherFlagLemma : HigherFlagLemma := by
  intro n lam μ D s
  exact ⟨fun _ _ => higherFlags_iff_values, flagRestriction_range lam μ D s⟩

end LeanSF.QtKostka
