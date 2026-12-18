module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-! The coefficient at the sum of arbitrary individual degree bounds is the product of the bounded top coefficients. -/

@[expose] public section

namespace LeanSF

theorem polynomial_coeff_prod_of_bounds {A ι : Type*} [CommSemiring A]
    (s : Finset ι) (P : ι → Polynomial A) (n : ι → ℕ)
    (h : ∀ j ∈ s, (P j).natDegree ≤ n j) :
    (∏ j ∈ s, P j).coeff (∑ j ∈ s, n j) = ∏ j ∈ s, (P j).coeff (n j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hs : ∀ k ∈ s, (P k).natDegree ≤ n k := fun k hk => h k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (h j (Finset.mem_insert_self _ _))
        ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum hs)), ih hs]

end LeanSF
