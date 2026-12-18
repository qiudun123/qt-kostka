module

public import Papers.QtKostka.FiberFiltration

/-!
# Invariant dimensions on the fiber

The coordinates from (45) count dimensions at all integer cutoffs. At
the full degree there are no missing words, so the coordinate map is
also onto. At successive degrees the difference counts the exact level.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace Module
open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- The word statistic used to take differences of the two consecutive cutoffs. -/
noncomputable def exactContent (μ : Nat.Partition n) (d : ℕ) (D : Finset (Fin n))
    (α : Fin k → ℕ) : Finset (ContentFiber μ α D) :=
  Finset.univ.filter fun w => fillingDegree μ w.val.val = d

/-- The first positions in (45) count the dimension of the original invariant space. -/
theorem card_contentFirstOnFiber (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) (d : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    (contentFirstOnFiber μ d D α).card = finrank (ColorField n) (invariantFirst μ d D α) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (ContentFiber μ α D) := contentFiberOrder μ α D
  unfold contentFirstOnFiber
  dsimp only
  rw [card_firstPositions]
  exact LinearMap.finrank_range_of_inj (fixedCoordinates_injective μ d D hα)

/-- The filtered dimension formula in the proof of Theorem 4.12, including j = -1. -/
theorem finrank_invariantFirst (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) (d : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    finrank (ColorField n) (invariantFirst μ d D α) =
      (Finset.univ.filter fun w : ContentFiber μ α D => (fillingDegree μ w.val.val : ℤ) ≤ d).card :=
  (card_contentFirstOnFiber μ D hα d).symm.trans (congrArg Finset.card
    (contentFirstOnFiber_eq μ hα d D))

/-- Subtracting the preceding level counts the words of exact degree. -/
theorem finrank_invariantFirst_step (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) (d : ℕ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    (exactContent μ d D α).card +
      finrank (ColorField n) (invariantFirst μ ((d : ℤ)-1) D α) =
      finrank (ColorField n) (invariantFirst μ d D α) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  rw [finrank_invariantFirst μ D hα, finrank_invariantFirst μ D hα]
  exact cardinal_step (fun w : ContentFiber μ α D => fillingDegree μ w.val.val) d

/-- All word coordinates occur at N, the largest degree. -/
theorem fixedCoordinates_surjective (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) :
    Function.Surjective (fixedCoordinates μ (n.choose 2) D α) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj (fixedCoordinates_injective μ _ D hα),
    finrank_invariantFirst μ D hα, finrank_pi]
  rw [Finset.filter_true_of_mem (fun w _ => Int.ofNat_le.mpr (fillingDegree_le μ w.val.val)),
    Finset.card_univ]

/-- Hence (45) at N is a linear identification with the whole word function space. -/
noncomputable def fullWordCoordinates (μ : Nat.Partition n) (D : Finset (Fin n))
    (hα : IsWeakComposition n α) :
    invariantFirst μ (n.choose 2) D α ≃ₗ[ColorField n] (ContentFiber μ α D → ColorField n) :=
  LinearEquiv.ofBijective _ ⟨fixedCoordinates_injective μ _ D hα,
    fixedCoordinates_surjective μ D hα⟩

end LeanSF.QtKostka
