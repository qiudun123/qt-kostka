module

public import Papers.QtKostka.RefinementValues
public import Papers.QtKostka.OrbitDuality

/-!
# The least refinement in the order of fillings

The standard word maximizes the descending tuple of positions. At a
hypothetical first failure, each of the two different positions must be
occupied in the other word by a smaller label. Their comparisons would
then violate increasing standardization within one letter.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {w : Fin n → Fin k} {T : StandardWord n}

/-- Of all the position tuples over a word, the standardized one is largest. -/
theorem positionKey_standardize_max (h : IsRefinement α w T) :
    positionKey T ≤ positionKey (standardize w) := by
  by_contra! he
  obtain ⟨i, hp, hi⟩ := he
  obtain ⟨j, hj, hj'⟩ := later_source (standardize w) T i hp hi.ne
  obtain ⟨l, hl, hl'⟩ := later_source T (standardize w) i (fun a ha => (hp a ha).symm) hi.ne.symm
  have hab : T ((standardize w).symm i.rev) < T (T.symm i.rev) := by
    rw [hj', T.apply_symm_apply, T.apply_symm_apply]
    exact Fin.rev_lt_rev.mpr hj
  have hba : standardize w (T.symm i.rev) < standardize w ((standardize w).symm i.rev) := by
    rw [hl', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Fin.rev_lt_rev.mpr hl
  exact (refinement_inversion h hab hba).2.not_ge hi.le

/-- The first assertion of Lemma 4.7, with the two levels of the actual order. -/
theorem standardize_le_refinement (μ : Nat.Partition n) (h : IsRefinement α w T) :
    fillingKey μ (standardize w) ≤ fillingKey μ T := by
  by_contra! he
  rcases (fillingKey_lt_iff μ _ _).mp he with he | he
  · rw [descents_standardize] at he
    exact he.not_ge (descentKey_mono (refinement_descents μ h).1)
  · exact he.2.not_ge (positionKey_standardize_max h)

/-- Standardization is injective on each fixed content. -/
theorem standardize_injective (n : ℕ) (α : Fin k → ℕ) :
    Function.Injective (fun v : ContentWords n α => standardize v.val) := by
  intro u v he
  have hu := (standardize_refines u.property).underlying_eq u.property.total
  have hv := (standardize_refines v.property).underlying_eq u.property.total
  change standardize u.val = standardize v.val at he
  rw [he] at hu
  exact Subtype.ext (hu.symm.trans hv)

/-- The order on words of fixed content uses their standardized fillings. -/
noncomputable abbrev fixedContentOrder (μ : Nat.Partition n) (α : Fin k → ℕ) :
    LinearOrder (ContentWords n α) :=
  LinearOrder.lift' (fun v : ContentWords n α => fillingKey μ (standardize v.val))
    ((fillingKey_injective μ).comp (standardize_injective n α))

/-- Words of the specified content and descent set. -/
abbrev ContentFiber (μ : Nat.Partition n) (α : Fin k → ℕ) (D : Finset (Fin n)) :=
  {v : ContentWords n α // descents μ v.val = D}

/-- The same order restricted to a fixed descent word. -/
noncomputable abbrev contentFiberOrder (μ : Nat.Partition n) (α : Fin k → ℕ)
    (D : Finset (Fin n)) : LinearOrder (ContentFiber μ α D) :=
  LinearOrder.lift' (fun v : ContentFiber μ α D => fillingKey μ (standardize v.val.val))
    (((fillingKey_injective μ).comp (standardize_injective n α)).comp Subtype.val_injective)

/-- The standardized word is in the required descent fiber. -/
noncomputable def standardizeFiber {μ : Nat.Partition n} {D : Finset (Fin n)}
    (u : ContentFiber μ α D) : DescentFiber μ D :=
  ⟨standardize u.val.val, (descents_standardize μ _).trans u.property⟩

end LeanSF.QtKostka
