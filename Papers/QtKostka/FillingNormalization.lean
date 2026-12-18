module

public import Papers.QtKostka.FillingFunction
public import SymmetricFunctions.Core.Macdonald

/-!
# One-letter evaluation and nonnegative polynomial weights

Evaluate the actual filling function on a singleton. For every Schur
coordinate construct the natural polynomial recording all odd terms,
using the two indeterminates of the coefficient field.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {R : Type*} [CommRing R]

/-- A filling by the unique letter has neither descents nor attacking inversions. -/
theorem fillingWeight_single (u v : R) (μ : Nat.Partition n) (w : Fin n → Fin 1) :
    fillingWeight u v μ w = 1 := by
  have h : ∀ i j, ¬ w i < w j := fun i j => not_lt_of_ge (Subsingleton.elim (w i) (w j)).ge
  simp [fillingWeight, inversion, inversionCount, inversionPairs, majorIndex, descents, h]

/-- The normalization on the genuine one-letter alphabet. -/
theorem oneAlphabet_fillingFunction (u v : R) (μ : Nat.Partition n) :
    oneAlphabet R (fillingFunction u v μ).val = 1 := by
  change MvPolynomial.aeval (fun _ : Fin 1 => (1 : R))
    (specialize R 1 (fillingFunction u v μ).val).val = 1
  rw [specialize_fillingFunction, fillingPolynomial]
  simp only [fillingWeight_single, one_smul, Finset.univ_unique, Finset.sum_singleton,
    map_prod, MvPolynomial.aeval_X, Finset.prod_const_one]

/-- Natural polynomial counted with multiplicities, before embedding into the field. -/
noncomputable def oddPolynomial (lam μ : Nat.Partition n) : NaturalParameterPolynomial :=
  ∑ w ∈ oddWords lam μ, MvPolynomial.X 0 ^ inversion μ w.val *
    MvPolynomial.X 1 ^ majorIndex μ w.val

/-- The coordinate of the filling sum lies in the faithful natural subsemiring. -/
theorem naturalParameterEmbedding_oddPolynomial (lam μ : Nat.Partition n) :
    naturalParameterEmbedding (oddPolynomial lam μ) =
      (schurBasis RationalFunction n).repr (fillingFunction q t μ) lam := by
  rw [fillingFunction_repr]
  simp only [oddPolynomial, map_sum, map_mul, map_pow, naturalParameterEmbedding_X, q, t]

/-- At (1,1) the number of terms is the number of standard tableaux. -/
theorem oddPolynomial_at_one (lam μ : Nat.Partition n) :
    MvPolynomial.eval (fun _ => (1 : ℕ)) (oddPolynomial lam μ) = Fintype.card (SYT lam) := by
  simp only [oddPolynomial, map_sum, map_mul, map_pow, MvPolynomial.eval_X, one_pow,
    Finset.sum_const, smul_eq_mul, mul_one, oddWords_card]

end LeanSF.QtKostka
