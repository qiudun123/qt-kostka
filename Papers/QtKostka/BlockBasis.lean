module

public import Papers.QtKostka.BlockBounds

/-!
# The block basis theorem

The basis here is a basis of the invariant subspace with its actual
inclusion into the ambient function space. Its coordinates are evaluations
of the distinct-monomial sums in (47).
-/

@[expose] public section

namespace LeanSF.QtKostka

open Module
open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- Complete the evaluated family to a basis by equality of dimensions. -/
noncomputable def fillingBlockBasis (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (rev : Bool) (d : ℤ) :
    Basis ↥(lowAdmissible n d α) (ColorField n)
      (blockInvariants α (tau n) (fillingOperator μ rev) (fillingSpace μ d)) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact basisOfLinearIndependentOfCardEqFinrank' _ (blockVector_independent μ hα rev d)
    ((Fintype.card_coe _).trans (finrank_polynomialInvariants μ hα rev d).symm)

/-- Each basis vector is exactly the polynomial evaluated at the box coordinates. -/
theorem fillingBlockBasis_apply (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (rev : Bool) (d : ℤ) (e : ↥(lowAdmissible n d α)) (T : StandardWord n) :
    (fillingBlockBasis μ hα rev d e).val T =
      MvPolynomial.eval (coordinates μ T) (blockMonomial (ColorField n) e.val) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  rw [fillingBlockBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl

/-- Theorem 4.8, including both actions and the first positions on every descent fiber. -/
def BlockBasis : Prop :=
  ∀ (n k : ℕ) (μ : Nat.Partition n) (α : Fin k → ℕ), IsWeakComposition n α →
    ∀ d : ℤ,
    (∀ rev : Bool, ∃ B : Basis ↥(lowAdmissible n d α) (ColorField n)
        (blockInvariants α (tau n) (fillingOperator μ rev) (fillingSpace μ d)),
      ∀ e T, (B e).val T = MvPolynomial.eval (coordinates μ T)
        (blockMonomial (ColorField n) e.val)) ∧
    ∀ D, contentFirstOnFiber μ d D α =
      Finset.univ.filter (fun w : ContentFiber μ α D => (fillingDegree μ w.val.val : ℤ) ≤ d)

/-- The block basis and formula (51) hold throughout the integer filtration. -/
theorem blockBasis : BlockBasis := by
  intro n k μ α hα d
  exact ⟨fun rev => ⟨fillingBlockBasis μ hα rev d, fillingBlockBasis_apply μ hα rev d⟩,
    contentFirstOnFiber_eq μ hα d⟩

end LeanSF.QtKostka
