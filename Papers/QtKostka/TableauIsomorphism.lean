module

public import Papers.QtKostka.StandardSquares
public import Papers.QtKostka.TableauSurjective

/-!
# Splitting the type A Hecke algebra over the chosen color field

The power-sum calculation and the regular basis give matching
dimensions. Thus the simultaneous surjection built from Murphy
elements is an algebra isomorphism, including in characteristic two.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The algebra and the product of matrix algebras have equal dimensions. -/
theorem tableauProduct_finrank (n : ℕ) :
    Module.finrank (ColorField n) (Hecke n (tau n)) =
      Module.finrank (ColorField n) (TableauBlocks n) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  rw [hecke_finrank, finrank_tableauBlocks, sum_sq_tableau]

/-- The actual tableau actions are jointly faithful. -/
theorem tableauProduct_injective (n : ℕ) : Function.Injective (tableauProduct n) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ := hecke_finite n (tau n)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (tableauProduct_finrank n) (f := (tableauProduct n).toLinearMap)).mpr
      (tableauProduct_surjective n)

/-- Explicit split matrix algebra description over the actual finite field. -/
noncomputable def tableauIsomorphism (n : ℕ) :
    Hecke n (tau n) ≃ₐ[ColorField n] TableauBlocks n :=
  AlgEquiv.ofBijective (tableauProduct n)
    ⟨tableauProduct_injective n,tableauProduct_surjective n⟩

/-- Equality can be tested simultaneously on the tableau spaces. -/
theorem eq_of_tableauAction {p q : Hecke n (tau n)}
    (h : ∀ μ : Nat.Partition n, tableauAction μ p = tableauAction μ q) : p = q :=
  tableauProduct_injective n (funext h)

/-- The interpolation formula is also a left inverse. -/
theorem tableauBlocks_sum (p : Hecke n (tau n)) :
    ∑ μ : Nat.Partition n, tableauBlock μ (tableauAction μ p) = p :=
  tableauProduct_injective n (tableauProduct_sum (tableauProduct n p))

end LeanSF.QtKostka
