module

public import Papers.QtKostka.OddFormula

/-!
# The three sums in the proof of Theorem 1.1

Keep the intermediate weighted sum over the selected content words.
The lower cutoff in the first sum is the actual shift and no term of
negative degree occurs.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- Extract the Schur coefficient directly from the stable refinement. -/
theorem modifiedKostka_refinement (lam μ : Nat.Partition n) :
    modifiedKostka lam μ =
      ∑ D ∈ (descentDomain μ).powerset, ∑ d ∈ Finset.Icc (degreeShift μ D) (n.choose 2),
        q ^ (d - degreeShift μ D) * t ^ majorShift μ D *
          (schurBasis RationalFunction n).repr (refinedFunction RationalFunction μ D d) lam := by
  rw [modifiedKostka, modifiedMacdonald_refined]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

/-- Replacing each coefficient with the cardinality of its odd fiber
gives the intermediate expression in terms of the two shifts. -/
theorem refinement_sum_odd {R : Type*} [CommRing R] (x y : R) (lam μ : Nat.Partition n) :
    (∑ D ∈ (descentDomain μ).powerset, ∑ d ∈ Finset.Icc (degreeShift μ D) (n.choose 2),
        x ^ (d - degreeShift μ D) * y ^ majorShift μ D *
          (schurBasis R n).repr (refinedFunction R μ D d) lam) =
      ∑ w ∈ oddWords lam μ, levelWeight x y μ (descents μ w.val) (fillingDegree μ w.val) := by
  simp_rw [← fillingWeight_eq]
  rw [← show (schurBasis R n).repr (fillingFunction x y μ) lam =
    ∑ w ∈ oddWords lam μ, fillingWeight x y μ w.val from fillingFunction_repr x y lam μ]
  simp only [fillingFunction, levelWeight, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul]

/-- Each selected word has exactly the displayed two exponents. -/
theorem odd_weight_shifts {R : Type*} [CommRing R] (x y : R) (lam μ : Nat.Partition n) :
    (∑ w ∈ oddWords lam μ, levelWeight x y μ (descents μ w.val) (fillingDegree μ w.val)) =
      ∑ w ∈ oddWords lam μ, x ^ inversion μ w.val * y ^ majorIndex μ w.val :=
  Finset.sum_congr rfl fun w _ => (fillingWeight_eq x y μ w.val).symm

end LeanSF.QtKostka
