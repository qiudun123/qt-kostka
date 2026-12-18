module

public import Papers.QtKostka.OutputRestriction

/-!
# Output range of the incidence table

The two statements concern the integer placement procedure via its color
values. The ambient space is the one defined from the descent filtration
and the prescribed opposite product.
-/

@[expose] public section

namespace LeanSF.QtKostka

/-- Pointwise range statement, including an empty word fiber. -/
theorem outputValues_range {n : ℕ} (lam μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ)
    (v : ContentFiber μ (partitionRow lam) D → ColorField n) :
    (∃ S ⊆ lowColumns lam s, HigherFlags μ D S ∧ outputValues μ D S = v) ↔
      v ∈ partitionOutput lam μ D s := by
  constructor
  · rintro ⟨S,hs,h,rfl⟩
    exact outputValues_mem hs h
  · exact outputValues_realize

/-- Lemma 5.11, with the range expressed as equality of sets of functions. -/
def OutputValueLemma : Prop :=
  ∀ (n : ℕ) (lam μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ),
    (∀ S ⊆ lowColumns lam s, HigherFlags μ D S → ∀ w : OutputWord lam,
      descentKey D < descentKey (descents μ w.val) → lineValue μ S (.inl w) = 0) ∧
    {v | ∃ S ⊆ lowColumns lam s, HigherFlags μ D S ∧ outputValues μ D S = v} =
      (partitionOutput lam μ D s : Set (ContentFiber μ (partitionRow lam) D → ColorField n))

/-- Higher flags force vanishing on higher output words and the exact image on the fiber. -/
theorem outputValueLemma : OutputValueLemma := by
  intro n lam μ D s
  refine ⟨fun _ _ h => lineValue_output_zero h, ?_⟩
  exact Set.ext (outputValues_range lam μ D s)

end LeanSF.QtKostka
