module

public import Papers.QtKostka.FixedCoordinates

/-!
# First positions in fixed-content coordinates

The first-position operation is applied to the image of the appropriate
injective map. Both word orders use the standardized filling, with the
same ambient comparison before and after fixing the descent word.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace
open scoped Classical

variable {n k : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {d : ℤ}
  {α : Fin k → ℕ}

/-- First positions of the full polynomial invariants as functions on words. -/
noncomputable def contentFirst (μ : Nat.Partition n) (d : ℤ) (α : Fin k → ℕ) :
    Finset (ContentWords n α) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (ContentWords n α) := fixedContentOrder μ α
  exact firstPositions (LinearMap.range (allWordCoordinates μ d α))

/-- First positions in the image of (45). -/
noncomputable def contentFirstOnFiber (μ : Nat.Partition n) (d : ℤ) (D : Finset (Fin n))
    (α : Fin k → ℕ) : Finset (ContentFiber μ α D) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (ContentFiber μ α D) := contentFiberOrder μ α D
  exact firstPositions (LinearMap.range (fixedCoordinates μ d D α))

/-- A witness for a realized first word, written directly in terms of its original function. -/
theorem mem_contentFirst {w : ContentWords n α} :
    w ∈ contentFirst μ d α ↔
      ∃ F : invariantPolynomials μ d α, F.val (standardize w.val) ≠ 0 ∧
        ∀ v : ContentWords n α, fillingKey μ (standardize v.val) < fillingKey μ (standardize w.val) →
          F.val (standardize v.val) = 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (ContentWords n α) := fixedContentOrder μ α
  unfold contentFirst
  rw [mem_firstPositions]
  constructor
  · rintro ⟨f, ⟨F, rfl⟩, h⟩
    exact ⟨F, h⟩
  · rintro ⟨F, h⟩
    exact ⟨_, ⟨F, rfl⟩, h⟩

/-- The witness on the fixed descent fiber. -/
theorem mem_contentFirstOnFiber {w : ContentFiber μ α D} :
    w ∈ contentFirstOnFiber μ d D α ↔
      ∃ g : invariantFirst μ d D α, g.val (standardizeFiber w) ≠ 0 ∧
        ∀ v : ContentFiber μ α D,
          fillingKey μ (standardize v.val.val) < fillingKey μ (standardize w.val.val) →
          g.val (standardizeFiber v) = 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (ContentFiber μ α D) := contentFiberOrder μ α D
  unfold contentFirstOnFiber
  rw [mem_firstPositions]
  constructor
  · rintro ⟨f, ⟨g, rfl⟩, h⟩
    exact ⟨g, h⟩
  · rintro ⟨g, h⟩
    exact ⟨_, ⟨g, rfl⟩, h⟩

/-- An ambient first position forces vanishing at all earlier descent words. -/
theorem first_vanish_earlier {w : ContentWords n α}
    (F : invariantPolynomials μ d α)
    (hz : ∀ v : ContentWords n α, fillingKey μ (standardize v.val) <
      fillingKey μ (standardize w.val) → F.val (standardize v.val) = 0)
    (T : StandardWord n) (ht : descentKey (descents μ T) < descentKey (descents μ w.val)) :
    F.val T = 0 := by
  have hα := w.property.total
  let v : ContentWords n α := ⟨underlyingWord hα T, underlyingWord_content hα T⟩
  have hv : IsRefinement α v.val T := underlyingWord_refines hα T
  rw [invariantPolynomials_value F v hv, allWordCoordinates_apply]
  apply hz v
  apply (fillingKey_lt_iff μ _ _).mpr
  left
  rw [descents_standardize, descents_standardize]
  exact (descentKey_mono (refinement_descents μ hv).1).trans_lt ht

/-- Both directions of (46). The two membership statements use the same word. -/
theorem contentFirstOnFiber_iff (w : ContentFiber μ α D) :
    w ∈ contentFirstOnFiber μ d D α ↔ w.val ∈ contentFirst μ d α := by
  rw [mem_contentFirstOnFiber, mem_contentFirst]
  constructor
  · rintro ⟨g, hg, hz⟩
    obtain ⟨F, hp, hv, he⟩ := invariantFirst_lift g.property
    refine ⟨⟨F, hp⟩, (he (standardizeFiber w)).trans_ne hg, ?_⟩
    intro v h
    have h' := (fillingKey_lt_iff μ _ _).mp h
    rw [descents_standardize, descents_standardize, w.property] at h'
    rcases h' with hl | ⟨hd, _⟩
    · apply hv
      change descentKey (descents μ (standardize v.val)) < descentKey D
      rw [descents_standardize]
      exact hl
    · exact (he (standardizeFiber ⟨v, hd⟩)).trans (hz ⟨v, hd⟩ h)
  · rintro ⟨F, hf, hz⟩
    let g : DescentFiber μ D → ColorField n := fun T => F.val T.val
    have hl : FiberLift false F.val g := by
      refine ⟨fun T h => first_vanish_earlier (w := w.val) F hz T ?_, fun _ => rfl⟩
      rw [w.property]
      exact h
    exact ⟨⟨g, hl.invariantFirst_of_fixed F.property⟩, hf, fun v h => hz v.val h⟩

end LeanSF.QtKostka
