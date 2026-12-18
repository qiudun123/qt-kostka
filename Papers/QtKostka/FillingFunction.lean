module

public import Papers.QtKostka.FillingWeights

/-!
# A stable symmetric function from the weighted filling sums

Use the refined functions to construct a stable symmetric function.
Its restriction is the original sum over all fillings on every finite
alphabet. Extract its Schur coefficient from the same incidence test.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {R : Type*} [CommRing R]

/-- The weighted polynomial in the original entries of the filling. -/
noncomputable def fillingPolynomial (q t : R) (μ : Nat.Partition n) (k : ℕ) :
    MvPolynomial (Fin k) R :=
  ∑ w : Fin n → Fin k, fillingWeight q t μ w • ∏ i, MvPolynomial.X (w i)

/-- The proposed expression on the right of (19), in the stable homogeneous submodule. -/
noncomputable def fillingFunction (q t : R) (μ : Nat.Partition n) : homogeneousSubmodule R n :=
  ∑ D ∈ (descentDomain μ).powerset, ∑ d ∈ Finset.Icc (degreeShift μ D) (n.choose 2),
    levelWeight q t μ D d • refinedFunction R μ D d

/-- Recover the filling polynomial even if the alphabet is smaller than the degree. -/
theorem specialize_fillingFunction (q t : R) (μ : Nat.Partition n) (k : ℕ) :
    (specialize R k (fillingFunction q t μ).val).val = fillingPolynomial q t μ k := by
  change homogeneousPolynomialSpecialize R k n (fillingFunction q t μ) = _
  rw [fillingPolynomial, sum_fillingWeight q t μ Finset.univ (fun w : Fin n → Fin k => w)]
  simp only [fillingFunction, map_sum, map_smul, homogeneousPolynomialSpecialize_apply,
    specialize_refinedFunction, refinedPolynomial, refinedWords]

/-- Finite-alphabet symmetry follows without using the Macdonald identity. -/
theorem fillingPolynomial_symmetric (q t : R) (μ : Nat.Partition n) (k : ℕ) :
    (fillingPolynomial q t μ k).IsSymmetric := by
  rw [← specialize_fillingFunction]
  exact (specialize R k (fillingFunction q t μ).val).property

/-- The actual odd-word sum is the Schur coordinate of the filling function. -/
theorem fillingFunction_repr (q t : R) (lam μ : Nat.Partition n) :
    (schurBasis R n).repr (fillingFunction q t μ) lam =
      ∑ w ∈ oddWords lam μ, q ^ inversion μ w.val * t ^ majorIndex μ w.val := by
  have h := sum_fillingWeight q t μ (oddWords lam μ) Subtype.val (fun _ => (1 : R))
  simp only [smul_eq_mul, mul_one, Finset.sum_const, nsmul_one] at h
  change _ = ∑ w ∈ oddWords lam μ, fillingWeight q t μ w.val
  rw [h, fillingFunction]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, refinedFunction_repr_odd]
  apply Finset.sum_congr rfl
  intro D _
  apply Finset.sum_congr rfl
  intro d _
  rw [← oddLevel_filter_card, oddLevel, Finset.filter_filter]
  simp only [and_comm]

end LeanSF.QtKostka
