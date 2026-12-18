module

public import Papers.QtKostka.TableauBlocks
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Surjectivity onto all tableau matrix blocks

Summing the preimages gives surjectivity onto the full product of
endomorphism algebras. The resulting bound on the sum of squares
precedes the independent combinatorial count.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The product of all endomorphism algebras with independent shape blocks. -/
abbrev TableauBlocks (n : ℕ) :=
  ∀ lam : Nat.Partition n, Module.End (ColorField n) (TableauSpace lam)

/-- The simultaneous action of the type A algebra on standard tableaux. -/
noncomputable def tableauProduct (n : ℕ) :
    Hecke n (tau n) →ₐ[ColorField n] TableauBlocks n := AlgHom.pi tableauAction

/-- Evaluation gives the operator of the chosen shape. -/
theorem tableauProduct_apply (p : Hecke n (tau n)) (lam : Nat.Partition n) :
    tableauProduct n p lam = tableauAction lam p := rfl

/-- An explicit preimage for an arbitrary family of operators. -/
theorem tableauProduct_sum (A : TableauBlocks n) :
    tableauProduct n (∑ μ, tableauBlock μ (A μ)) = A := by
  funext lam
  rw [tableauProduct_apply, map_sum, Finset.sum_eq_single_of_mem lam (Finset.mem_univ _)]
  · exact tableauBlock_self _ _
  · intro μ _ hm
    exact tableauBlock_off hm.symm _

/-- Simultaneous surjectivity of the algebra homomorphism. -/
theorem tableauProduct_surjective (n : ℕ) : Function.Surjective (tableauProduct n) :=
  fun A => ⟨_,tableauProduct_sum A⟩

/-- Dimension of one full matrix block. -/
theorem finrank_tableauBlock (lam : Nat.Partition n) :
    Module.finrank (ColorField n) (Module.End (ColorField n) (TableauSpace lam)) =
      Fintype.card (SYT lam) ^ 2 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  change Module.finrank (ColorField n) (TableauSpace lam →ₗ[ColorField n] TableauSpace lam) = _
  rw [Module.finrank_linearMap, finrank_tableauSpace, sq]

/-- The product dimension is the sum of the squared tableau counts. -/
theorem finrank_tableauBlocks (n : ℕ) :
    Module.finrank (ColorField n) (TableauBlocks n) =
      ∑ lam : Nat.Partition n, Fintype.card (SYT lam) ^ 2 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  unfold TableauBlocks
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun lam _ => finrank_tableauBlock lam

/-- The image already gives an upper bound on the squared dimensions. -/
theorem sum_sq_tableau_le (n : ℕ) :
    ∑ lam : Nat.Partition n, Fintype.card (SYT lam) ^ 2 ≤ n.factorial := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ := hecke_finite n (tau n)
  rw [← finrank_tableauBlocks, ← hecke_finrank n (tau n)]
  exact LinearMap.finrank_le_finrank_of_surjective (f := (tableauProduct n).toLinearMap)
    (tableauProduct_surjective n)

end LeanSF.QtKostka
