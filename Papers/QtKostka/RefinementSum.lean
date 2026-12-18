module

public import Papers.QtKostka.InvariantDimension

/-!
# The sum over refinements

The support of a fiber invariant is confined to refinements of words
of the same descent set. This is the key point in transferring the
pairing to word coordinates, even when the content has repeated letters.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace
open scoped Classical

variable {n k : ℕ} {μ : Nat.Partition n} {α : Fin k → ℕ} {d : ℤ} {D : Finset (Fin n)}

/-- The actual set of refinements in the prescribed descent class. -/
noncomputable def refinementFiber (w : ContentFiber μ α D) : Finset (DescentFiber μ D) :=
  Finset.univ.filter fun T => IsRefinement α w.val.val T.val

/-- Formula (73), summing an ambient function over all the indicated refinements. -/
noncomputable def refinementSum (μ : Nat.Partition n) (D : Finset (Fin n)) (α : Fin k → ℕ) :
    (DescentFiber μ D → ColorField n) →ₗ[ColorField n] (ContentFiber μ α D → ColorField n) where
  toFun g w := ∑ T ∈ refinementFiber w, g T
  map_add' g h := by funext w; simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a g := by
    funext w
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]

/-- Exact formula, without weights or multiplicities on the refinement set. -/
theorem refinementSum_apply (g : DescentFiber μ D → ColorField n) (w : ContentFiber μ α D) :
    refinementSum μ D α g w = ∑ T ∈ refinementFiber w, g T := rfl

/-- A refinement determines the single possible summand in the transpose. -/
theorem refinement_sum_at (hα : IsWeakComposition n α) (f : invariantFirst μ d D α)
    (T : DescentFiber μ D) :
    (∑ w : ContentFiber μ α D,
      if IsRefinement α w.val.val T.val then fixedCoordinates μ d D α f w else 0) = f.val T := by
  let v : ContentWords n α := ⟨underlyingWord hα T.val, underlyingWord_content hα T.val⟩
  have ht : IsRefinement α v.val T.val := underlyingWord_refines hα T.val
  have hu (w : ContentFiber μ α D) (hw : IsRefinement α w.val.val T.val) : w.val = v :=
    Subtype.ext (hw.underlying_eq hα).symm
  rw [invariantFirst_value f v T ht]
  split_ifs with hv
  · rw [Finset.sum_eq_single_of_mem (⟨v, hv⟩ : ContentFiber μ α D) (Finset.mem_univ _)]
    · exact ite_eq_left ht
    · intro w _ hw
      exact ite_eq_right (fun h => hw (Subtype.ext (hu w h)))
  · apply Finset.sum_eq_zero
    intro w _
    apply ite_eq_right
    intro h
    exact hv (by rw [← hu w h]; exact w.property)

/-- The dot product after summing over refinements equals the original dot product. -/
theorem refinementSum_pairing (hα : IsWeakComposition n α) (f : invariantFirst μ d D α)
    (g : DescentFiber μ D → ColorField n) :
    (∑ w, refinementSum μ D α g w * fixedCoordinates μ d D α f w) =
      ∑ T, g T * f.val T := by
  simp only [refinementSum_apply, refinementFiber, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← refinement_sum_at hα f T, Finset.mul_sum]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul]

/-- Equivalent orientation in the notation of the paper. -/
theorem pairing_refinementSum (hα : IsWeakComposition n α) (f : invariantFirst μ d D α)
    (g : DescentFiber μ D → ColorField n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    pairing (ColorField n) _ f.val g =
      pairing (ColorField n) _ (fixedCoordinates μ d D α f) (refinementSum μ D α g) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  rw [(pairing_isSymm _ _).eq f.val g, (pairing_isSymm _ _).eq (fixedCoordinates μ d D α f),
    pairing_apply, pairing_apply, refinementSum_pairing hα]

end LeanSF.QtKostka
