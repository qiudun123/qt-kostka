module

public import Papers.QtKostka.SortingElement

/-!
# Adjoint of the sorting product

The reversal of chronological order is part of the result. It gives
the opposite product on the entire orbit and also after restriction
to any descent class, with the same list of indices.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)}

/-- Applying the first recorded exchange to the input of the remaining factors. -/
theorem sortingOperator_cons {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (t : K) (U : Fin (n-1) → Module.End K V) (i : Fin (n-1)) (r : List (Fin (n-1))) (v : V) :
    sortingOperator t U (i :: r) v = sortingOperator t U r ((t-1) • v - U i v) := rfl

/-- Generator adjointness implies adjointness for every finite product. -/
theorem sortingOperator_adjoint {K A : Type*} [Field K] [Fintype A]
    {t : K} {U H : Fin (n-1) → Module.End K (A → K)}
    (ha : ∀ i, ExchangeAdjoint t (U i) (H i)) (r : List (Fin (n-1))) (f g : A → K) :
    pairing K A (sortingOperator t U r f) g = pairing K A f (oppositeProduct H r g) := by
  induction r generalizing f with
  | nil => rfl
  | cons i r ih =>
    rw [sortingOperator_cons, ih, ha, oppositeProduct, Module.End.mul_apply]

/-- Formula (72) on the whole permutation orbit. -/
theorem fillingSorting_adjoint (μ : Nat.Partition n) (r : List (Fin (n-1)))
    (F G : StandardWord n → ColorField n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    pairing (ColorField n) _ (sortingOperator (tau n) (fillingOperator μ false) r F) G =
      pairing (ColorField n) _ F (oppositeProduct (fillingOperator μ true) r G) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact sortingOperator_adjoint
    (fun i => exchangeAdjoint_of_sum (fillingOperator_adjoint μ i)) r F G

/-- Formula (72) on a fixed descent fiber. -/
theorem fiberSorting_adjoint (r : List (Fin (n-1))) (f g : DescentFiber μ D → ColorField n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    pairing (ColorField n) _ (sortingOperator (tau n) (fiberOperator μ D false) r f) g =
      pairing (ColorField n) _ f (oppositeProduct (fiberOperator μ D true) r g) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact sortingOperator_adjoint
    (fun i => exchangeAdjoint_of_sum (fiberOperator_adjoint i)) r f g

/-- The opposite product preserves G at every degree. -/
theorem oppositeProduct_mem_last {s : ℤ} {g : DescentFiber μ D → ColorField n}
    (r : List (Fin (n-1))) (hg : g ∈ lastSpace μ s D) :
    oppositeProduct (fiberOperator μ D true) r g ∈ lastSpace μ s D := by
  induction r with
  | nil => exact hg
  | cons i _ ih => exact fiberOperator_mem_last i ih

/-- A lift vanishing on higher descent sets stays a lift after the whole product. -/
theorem FiberLift.opposite {F : StandardWord n → ColorField n}
    {f : DescentFiber μ D → ColorField n} (h : FiberLift true F f) (r : List (Fin (n-1))) :
    FiberLift true (oppositeProduct (fillingOperator μ true) r F)
      (oppositeProduct (fiberOperator μ D true) r f) := by
  induction r with
  | nil => exact h
  | cons i _ ih => exact ih.exchange i

end LeanSF.QtKostka
