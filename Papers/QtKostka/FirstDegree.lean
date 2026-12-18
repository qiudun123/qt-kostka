module

public import Papers.QtKostka.GlobalFirst
public import Papers.QtKostka.FiberSwitch

/-!
# First positions in a descent fiber

Restrict the full result to the interval belonging to a fixed descent
set. The cardinality gives the dimension at every cutoff, including -1.
The opposite filtration counts the complementary degree tail.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace Module

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)}

/-- The first positions of F are the low-degree fillings of its own fiber. -/
theorem firstOnFiber_eq (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) :
    firstOnFiber μ d D =
      Finset.univ.filter fun T : DescentFiber μ D => (fillingDegree μ T.val : ℤ) ≤ d := by
  ext T
  simp only [firstOnFiber_iff, globalFirst_eq, mem_lowFillings, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- Theorem 3.7 for the manuscript range and the order of Definition 3.5. -/
def FiberFirst : Prop :=
  ∀ (n : ℕ) (μ : Nat.Partition n) (D : Finset (Fin n)), D ⊆ descentDomain μ →
    ∀ d : ℤ, 0 ≤ d → d ≤ (n.choose 2 : ℤ) →
      firstOnFiber μ d D =
        Finset.univ.filter fun T : DescentFiber μ D => (fillingDegree μ T.val : ℤ) ≤ d

/-- The first positions in every descent class have precisely the required degree bound. -/
theorem fiberFirst : FiberFirst := by
  intro n μ D _ d _ _
  exact firstOnFiber_eq μ D d

/-- Last positions of the opposite space are exactly the higher-degree fillings. -/
theorem lastOnFiber_eq (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) :
    lastOnFiber μ ((n.choose 2 : ℤ) - d - 1) D =
      Finset.univ.filter fun T : DescentFiber μ D => d < (fillingDegree μ T.val : ℤ) := by
  ext T
  simp only [lastOnFiber_iff, globalLast_iff_not_first, globalFirst_eq, mem_lowFillings,
    not_le, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Equation (32), including the d = -1 endpoint. -/
theorem finrank_firstSpace (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    finrank (ColorField n) (firstSpace μ d D) =
      (Finset.univ.filter fun T : DescentFiber μ D => (fillingDegree μ T.val : ℤ) ≤ d).card := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (DescentFiber μ D) := fiberOrder μ D
  rw [← firstOnFiber_eq]
  exact (card_firstPositions _).symm

/-- The opposite dimension counts precisely the strict degree tail. -/
theorem finrank_lastSpace (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    finrank (ColorField n) (lastSpace μ ((n.choose 2 : ℤ) - d - 1) D) =
      (Finset.univ.filter fun T : DescentFiber μ D => d < (fillingDegree μ T.val : ℤ)).card := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (DescentFiber μ D) := fiberOrder μ D
  rw [← lastOnFiber_eq]
  exact (card_lastPositions _).symm

/-- The two dimension comparisons used at the end of Corollary 3.9. -/
theorem finrank_opposite_spaces (hD : D ⊆ descentDomain μ) (d : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    let e := (n.choose 2 : ℤ) - d - 1
    finrank (ColorField n) (lastSpace μ e D) =
      finrank (ColorField n) (firstSpace μ e (complementDescents μ D)) ∧
    finrank (ColorField n) (lastSpace μ e D) =
      Fintype.card (DescentFiber μ D) - finrank (ColorField n) (firstSpace μ d D) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  refine ⟨(switchEquiv hD _).finrank_eq, ?_⟩
  exact (congrArg (fun V : Submodule (ColorField n) (DescentFiber μ D → ColorField n) =>
    finrank (ColorField n) V) (firstSpace_dual μ D d).symm).trans
    (finrank_orthogonal _)

end LeanSF.QtKostka
