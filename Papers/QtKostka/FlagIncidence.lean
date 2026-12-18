module

public import Papers.QtKostka.HitCounts

/-!
# Index types and the two flag rows of the table

Compare the finite exponent type with all natural sequences satisfying
the paper's inequalities. Unfold the four possible flag incidences and
both lists used in the output row.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- Forgetting the storage bounds is an equivalence with the ordinary sequences. -/
def admissibleEquiv (hα : IsWeakComposition n α) :
    Admissible n α ≃ {e : Fin n → ℕ // IsAdmissible α e} where
  toFun e := ⟨artinPowers e.val, e.property⟩
  invFun e := admissibleOf hα e.property
  left_inv _ := Subtype.ext (artinPowers_injective n rfl)
  right_inv _ := rfl

/-- There is exactly one placement per L column on an L row, with the
entry equal to zero for any U column. -/
theorem incidence_lower (lam μ : Nat.Partition n) (T : StandardWord n)
    (c z : Color n) (e : Admissible n (onesContent n))
    (f : Admissible n (partitionRow lam.conjugate)) :
    let b := placementColor μ z (artinPowers e.val ∘ T)
    incidence lam μ (.inr (.inl T),c) (.inl e,z) =
      (if c = b ∨ c = shiftedColor b then 1 else 0) ∧
      incidence lam μ (.inr (.inl T),c) (.inr f,z) = 0 := by
  simp [incidence,tableResidues,incidenceCount_list,placementResidues,placements_standard,colorHit]

/-- A U row has no L contribution. For U columns, index directly by
distinct placements of the sequence and keep all equal residue values. -/
theorem incidence_upper (μ : Nat.Partition n) (w : UpperWord lam)
    (c z : Color n) (e : Admissible n (onesContent n))
    (f : Admissible n (partitionRow lam.conjugate)) :
    incidence lam μ (.inr (.inr w),c) (.inl e,z) = 0 ∧
    incidence lam μ (.inr (.inr w),c) (.inr f,z) =
      ∑ p ∈ placements w (artinPowers f.val),
        if c = placementColor μ z p ∨ c = shiftedColor (placementColor μ z p) then 1 else 0 := by
  refine ⟨by simp [incidence,tableResidues,incidenceCount], ?_⟩
  let l := (placements w (artinPowers f.val)).toList
  change incidenceCount (l.map (placementColor μ z)) c = _
  rw [incidenceCount_list, List.map_map]
  exact Finset.sum_map_toList _ _

/-- The two column lists for a fixed O line, before summing hits. -/
theorem output_terms (μ : Nat.Partition n) (w : OutputWord lam)
    (z : Color n) (e : Admissible n (onesContent n))
    (f : Admissible n (partitionRow lam.conjugate)) :
    tableResidues μ (.inl w) (.inl e,z) = outputResidues μ w (artinPowers e.val,z) ∧
    tableResidues μ (.inl w) (.inr f,z) = (exchangePass (sortingSteps lam)
      (initialTerms f z)).flatMap (outputResidues μ w) := by
  exact ⟨by simp [tableResidues, columnTerms], rfl⟩

end LeanSF.QtKostka
