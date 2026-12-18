module

public import Papers.QtKostka.FiberInvariantLift

/-!
# Word coordinates of invariant functions

Evaluation at the standardization gives faithful coordinates both
globally and on the descent fiber. On the fiber, values at a refinement
of a word outside the fiber are forced to be zero.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {d : ℤ}
  {α : Fin k → ℕ}

/-- Coordinates on the full fixed-content word space immediately before Lemma 4.7. -/
noncomputable def allWordCoordinates (μ : Nat.Partition n) (d : ℤ) (α : Fin k → ℕ) :
    invariantPolynomials μ d α →ₗ[ColorField n] (ContentWords n α → ColorField n) :=
  (LinearMap.funLeft (ColorField n) (ColorField n)
    (fun w : ContentWords n α => standardize w.val)).comp (invariantPolynomials μ d α).subtype

/-- Pointwise rule for these coordinates. -/
theorem allWordCoordinates_apply (F : invariantPolynomials μ d α) (w : ContentWords n α) :
    allWordCoordinates μ d α F w = F.val (standardize w.val) := rfl

/-- Each global value can be read off at the underlying word. -/
theorem invariantPolynomials_value (F : invariantPolynomials μ d α) (w : ContentWords n α)
    {T : StandardWord n} (ht : IsRefinement α w.val T) :
    F.val T = allWordCoordinates μ d α F w :=
  (blockFixed_iff_refinements μ w.property.total false F.val).mp
    (mem_blockInvariants.mp F.property).2 w.val w.property T ht

/-- The identification with a subspace of functions on words is injective. -/
theorem allWordCoordinates_injective (μ : Nat.Partition n) (d : ℤ)
    (hα : IsWeakComposition n α) : Function.Injective (allWordCoordinates μ d α) := by
  intro F G he
  apply Subtype.ext
  funext T
  let w : ContentWords n α := ⟨underlyingWord hα T, underlyingWord_content hα T⟩
  have h : IsRefinement α w.val T := underlyingWord_refines hα T
  rw [invariantPolynomials_value F w h, invariantPolynomials_value G w h, he]

/-- The linear map of (45), with the descent condition on both sides. -/
noncomputable def fixedCoordinates (μ : Nat.Partition n) (d : ℤ) (D : Finset (Fin n))
    (α : Fin k → ℕ) :
    invariantFirst μ d D α →ₗ[ColorField n] (ContentFiber μ α D → ColorField n) :=
  (LinearMap.funLeft (ColorField n) (ColorField n) standardizeFiber).comp
    (invariantFirst μ d D α).subtype

/-- The value is precisely the value at the standardized filling of the given word. -/
theorem fixedCoordinates_apply (g : invariantFirst μ d D α) (w : ContentFiber μ α D) :
    fixedCoordinates μ d D α g w = g.val (standardizeFiber w) := rfl

/-- Full two-case reconstruction from (45). -/
theorem invariantFirst_value (g : invariantFirst μ d D α) (w : ContentWords n α)
    (T : DescentFiber μ D) (ht : IsRefinement α w.val T) :
    g.val T = if h : descents μ w.val = D then fixedCoordinates μ d D α g ⟨w, h⟩ else 0 := by
  obtain ⟨F, hp, hv, he⟩ := invariantFirst_lift g.property
  have hf := (blockFixed_iff_refinements μ w.property.total false F).mp
    (mem_blockInvariants.mp hp).2 w.val w.property T.val ht
  rw [← he T, hf]
  split_ifs with h
  · exact he (standardizeFiber ⟨w, h⟩)
  · apply hv
    change descentKey (descents μ (standardize w.val)) < descentKey D
    rw [descents_standardize]
    apply lt_of_le_of_ne _ ((descentKey_injective n).ne h)
    have hs := (refinement_descents μ ht).1
    rw [T.property] at hs
    exact descentKey_mono hs

/-- Formula (45) is injective for the original space F of polynomial restrictions. -/
theorem fixedCoordinates_injective (μ : Nat.Partition n) (d : ℤ) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) : Function.Injective (fixedCoordinates μ d D α) := by
  intro f g he
  apply Subtype.ext
  funext T
  let w : ContentWords n α := ⟨underlyingWord hα T.val, underlyingWord_content hα T.val⟩
  have h : IsRefinement α w.val T.val := underlyingWord_refines hα T.val
  rw [invariantFirst_value f w T h, invariantFirst_value g w T h, he]

end LeanSF.QtKostka
