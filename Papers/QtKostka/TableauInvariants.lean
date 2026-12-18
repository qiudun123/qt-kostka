module

public import Papers.QtKostka.StandardRefinement

/-!
# The two inverse maps for tableau invariants

Evaluate a fixed vector at standardizations of semistandard words.
The blockwise sorting path proves that expansion and evaluation are
mutually inverse, including zero values on the failed column tests.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- Every vector expanded from semistandard coordinates is fixed at all internal generators. -/
theorem tableauExpand_fixed (hα : IsWeakComposition n α) (f : SSYT lam α → ColorField n) :
    BlockFixed α (tau n) (tableauOperator lam) (tableauExpand lam hα f) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  intro i hi
  funext x
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hr : TableauRows lam (adjacentWord i x.val)
  · have he : extendTableau lam (tableauExpand lam hα f) (adjacentWord i x.val) =
        tableauExpand lam hα f x := by
      rw [tableauExpand_extended hα f hr, collapsedWord_adjacent hα hi]
      rfl
    rw [tableauOperator_apply, he, exchange, moveWeight]
    ring
  · exact (contentExchange_scalar (x.property.1.ratio hr)
      (extendTableau lam (tableauExpand lam hα f))).trans
        (congrArg (tau n * ·) (extendTableau_on _ x))

/-- Read coordinates by the increasing numbering with ties broken by reading order. -/
noncomputable def tableauEvaluate (lam : Nat.Partition n) (α : Fin k → ℕ) :
    TableauSpace lam →ₗ[ColorField n] (SSYT lam α → ColorField n) :=
  LinearMap.funLeft (ColorField n) (ColorField n) (fun w : SSYT lam α =>
    (⟨standardize w.val.val,(standardize_tableau_iff lam _).mpr w.property⟩ : SYT lam))

/-- Expanding and evaluating gives the identity on every coordinate. -/
theorem tableauEvaluate_expand (hα : IsWeakComposition n α) (f : SSYT lam α → ColorField n) :
    tableauEvaluate lam α (tableauExpand lam hα f) = f := by
  funext w
  change extendSemistandard lam α f (collapsedWord hα (standardize w.val.val)) = f w
  rw [collapsedWord_eq (w := w.val) hα (standardize_refines w.val.property)]
  change (if h : SemistandardWord lam w.val.val then f ⟨w.val,h⟩ else 0) = f w
  rw [dite_eq_left w.property]

/-- Evaluating a function and extending by zero agrees with extending the function first. -/
theorem tableauEvaluate_extended (f : TableauSpace lam) (w : ContentWords n α) :
    extendSemistandard lam α (tableauEvaluate lam α f) w =
      extendTableau lam f (standardize w.val) := by
  change (if h : SemistandardWord lam w.val then tableauEvaluate lam α f ⟨w,h⟩ else 0) = _
  by_cases hw : SemistandardWord lam w.val
  · rw [dite_eq_left hw]
    exact (extendTableau_on f ⟨_,(standardize_tableau_iff lam _).mpr hw⟩).symm
  rw [dite_eq_right hw, extendTableau_off f (mt (standardize_tableau_iff lam w.val).mp hw)]

/-- On the invariant subspace expansion after evaluation recovers the whole vector. -/
theorem tableauExpand_evaluate (hα : IsWeakComposition n α) {f : TableauSpace lam}
    (hf : BlockFixed α (tau n) (tableauOperator lam) f) :
    tableauExpand lam hα (tableauEvaluate lam α f) = f := by
  funext x
  change extendSemistandard lam α (tableauEvaluate lam α f) (collapsedWord hα x.val) = f x
  rw [tableauEvaluate_extended]
  exact (tableau_fixed_refinement hf (underlyingWord_content hα x.val)
    (underlyingWord_refines hα x.val) x.property.1).symm.trans (extendTableau_on f x)

end LeanSF.QtKostka
