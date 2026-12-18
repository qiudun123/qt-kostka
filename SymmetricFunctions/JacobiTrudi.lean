module

public import SymmetricFunctions.PartitionRows
public import SymmetricFunctions.PermutationSquares
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Schur functions from the Jacobi--Trudi determinant

For a partition `μ` of `n`, rows are indexed by `Fin (partitionLength μ)` and
the matrix entry `(i,j)` is `h_(μ_i-i+j)`.  Integer indices use `h_0 = 1`
and `h_r = 0` for `r < 0`.  The determinant defines the stable Schur function
over any commutative ring, including the empty determinant in degree zero.

The signed permutation expansion is homogeneous of degree `n`.  The index
sum and strict square comparison support the triangularity argument used
later for the homogeneous Schur basis; they introduce no new normalization.
-/

@[expose] public section

namespace LeanSF

/-- The integer index `μ_i - i + σ(i)` of the complete function in a permutation term of the
Jacobi--Trudi determinant, using zero-based row indices. -/
def jacobiTrudiIndex {n : ℕ} (μ : Nat.Partition n)
    (σ : Equiv.Perm (Fin (partitionLength μ))) (i : Fin (partitionLength μ)) : ℤ :=
  (partitionRow μ i : ℤ) - (i : ℕ) + (σ i : ℕ)

/-- The complete-function indices in every permutation term sum to the size `n` of the partition. -/
theorem jacobiTrudiIndex_sum {n : ℕ} (μ : Nat.Partition n)
    (σ : Equiv.Perm (Fin (partitionLength μ))) : ∑ i, jacobiTrudiIndex μ σ i = (n : ℤ) := by
  rw [show (∑ i, jacobiTrudiIndex μ σ i) = ∑ i, (partitionRow μ i : ℤ) from
    permutation_shift_sum (fun i => (partitionRow μ i : ℤ)) σ]
  exact_mod_cast partitionRow_sum μ

/-- If all Jacobi--Trudi indices in a permutation term are nonnegative, their natural-number
versions still sum to `n`. -/
theorem jacobiTrudiIndex_toNat_sum {n : ℕ} (μ : Nat.Partition n)
    (σ : Equiv.Perm (Fin (partitionLength μ))) (h : ∀ i, 0 ≤ jacobiTrudiIndex μ σ i) :
    ∑ i, (jacobiTrudiIndex μ σ i).toNat = n := by
  have hc : ∀ i, ((jacobiTrudiIndex μ σ i).toNat : ℤ) = jacobiTrudiIndex μ σ i := by
    intro i
    have hi := h i
    omega
  have hs := jacobiTrudiIndex_sum μ σ
  rw [← Finset.sum_congr rfl (fun i _ => hc i)] at hs
  exact_mod_cast hs

/-- For a nonidentity permutation, the sum of squares of its Jacobi--Trudi indices is strictly
larger than `partitionSquare μ`; this distinguishes the diagonal term in the triangularity
proof. -/
theorem jacobiTrudiIndex_square_lt {n : ℕ} (μ : Nat.Partition n)
    (σ : Equiv.Perm (Fin (partitionLength μ))) (hσ : σ ≠ 1) :
    (partitionSquare μ : ℤ) < ∑ i, (jacobiTrudiIndex μ σ i) ^ 2 := by
  rw [partitionSquare_eq_sum, Nat.cast_sum]
  have ha : Antitone (fun i => (partitionRow μ i : ℤ)) := by
    intro i j hij
    change (partitionRow μ j : ℤ) ≤ (partitionRow μ i : ℤ)
    exact Int.ofNat_le.mpr (partitionRow_antitone μ hij)
  simpa only [jacobiTrudiIndex, Nat.cast_pow] using
    antitone_permutation_square_lt (fun i => (partitionRow μ i : ℤ)) ha σ hσ

namespace SymmetricFunction

/-- Extend complete functions to integer indices by `h_r = 0` for negative `r` and the usual `h_r`
for nonnegative `r`. -/
noncomputable def completeInt (R : Type*) [CommRing R] (k : ℤ) : SymmetricFunction R :=
  if 0 ≤ k then complete R k.toNat else 0

/-- The integer-indexed complete function agrees with `h_k` at every natural index `k`. -/
@[simp] theorem completeInt_natCast (R : Type*) [CommRing R] (k : ℕ) :
    completeInt R k = complete R k := by simp [completeInt]

/-- At a nonnegative integer index, evaluate `completeInt` using the corresponding natural complete
function. -/
theorem completeInt_of_nonneg (R : Type*) [CommRing R] {k : ℤ} (hk : 0 ≤ k) :
    completeInt R k = complete R k.toNat := ite_eq_left hk

/-- A negative-index complete function vanishes, as required by the Jacobi--Trudi convention. -/
theorem completeInt_of_neg (R : Type*) [CommRing R] {k : ℤ} (hk : k < 0) :
    completeInt R k = 0 := ite_eq_right (not_le.mpr hk)

/-- The unsigned product `∏_i h_(μ_i-i+σ(i))` belonging to a permutation `σ` in the Jacobi--Trudi
expansion. -/
noncomputable def jacobiTrudiTerm (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n)
    (σ : Equiv.Perm (Fin (partitionLength μ))) : SymmetricFunction R :=
  ∏ i, completeInt R (jacobiTrudiIndex μ σ i)

/-- The identity-permutation term is `h_μ`, the product of the complete functions indexed by the
parts of `μ`. -/
theorem jacobiTrudiTerm_one (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    jacobiTrudiTerm R μ 1 = completeProduct R μ := by
  rw [completeProduct_eq_prod_rows, jacobiTrudiTerm]
  apply Finset.prod_congr rfl
  intro i _
  have hi : jacobiTrudiIndex μ 1 i = (partitionRow μ i : ℤ) := by
    simp only [jacobiTrudiIndex, Equiv.Perm.one_apply]
    omega
  rw [hi, completeInt_natCast]

/-- A permutation term vanishes as soon as one of its complete-function indices is negative. -/
theorem jacobiTrudiTerm_eq_zero_of_neg (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n)
    (σ : Equiv.Perm (Fin (partitionLength μ))) {i : Fin (partitionLength μ)}
    (hi : jacobiTrudiIndex μ σ i < 0) : jacobiTrudiTerm R μ σ = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact completeInt_of_neg R hi

/-- Every Jacobi--Trudi permutation term is homogeneous of degree `n`, with a negative index
yielding the zero term. -/
theorem jacobiTrudiTerm_isHomogeneous (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n)
    (σ : Equiv.Perm (Fin (partitionLength μ))) : IsHomogeneous (jacobiTrudiTerm R μ σ) n := by
  classical
  by_cases h : ∀ i, 0 ≤ jacobiTrudiIndex μ σ i
  · have hp := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
      (fun i => completeInt R (jacobiTrudiIndex μ σ i))
      (fun i => (jacobiTrudiIndex μ σ i).toNat) (w := Nat.succ) (by
        intro i _
        rw [completeInt_of_nonneg R (h i)]
        exact complete_isHomogeneous R _)
    change MvPolynomial.IsWeightedHomogeneous Nat.succ
      (∏ i, completeInt R (jacobiTrudiIndex μ σ i)) n
    simpa only [jacobiTrudiIndex_toNat_sum μ σ h] using hp
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [jacobiTrudiTerm_eq_zero_of_neg R μ σ (not_le.mp hi)]
    exact MvPolynomial.isWeightedHomogeneous_zero R Nat.succ n

/-- The same Jacobi--Trudi product, packaged in the degree-`n` homogeneous submodule with its
homogeneity proof. -/
noncomputable def homogeneousJacobiTrudiTerm (R : Type*) [CommRing R] {n : ℕ}
    (μ : Nat.Partition n) (σ : Equiv.Perm (Fin (partitionLength μ))) : homogeneousSubmodule R n :=
  ⟨jacobiTrudiTerm R μ σ, jacobiTrudiTerm_isHomogeneous R μ σ⟩

/-- The stable Jacobi--Trudi matrix with entry `h_(μ_i-i+j)` and size equal to the number of nonzero
parts of `μ`. -/
noncomputable def jacobiTrudiMatrix (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    Matrix (Fin (partitionLength μ)) (Fin (partitionLength μ)) (SymmetricFunction R) :=
  fun i j => completeInt R ((partitionRow μ i : ℤ) - (i : ℕ) + (j : ℕ))

/-- The stable Schur function `s_μ`, defined as the determinant of `jacobiTrudiMatrix`; coefficients
are integral, so any commutative ring is allowed. -/
noncomputable def schur (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    SymmetricFunction R := (jacobiTrudiMatrix R μ).det

/-- Expand `s_μ` as the signed sum of the products `jacobiTrudiTerm` over all row permutations. -/
theorem schur_eq_sum (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    schur R μ = ∑ σ : Equiv.Perm (Fin (partitionLength μ)),
      (((Equiv.Perm.sign σ : ℤ) : R) • jacobiTrudiTerm R μ σ) := by
  classical
  rw [schur, ← Matrix.det_transpose, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  change (((Equiv.Perm.sign σ : ℤ) : SymmetricFunction R) * jacobiTrudiTerm R μ σ) = _
  rw [Algebra.smul_def]
  congr 1

/-- The stable Schur function indexed by a partition of `n` is homogeneous of degree `n`. -/
theorem schur_isHomogeneous (R : Type*) [CommRing R] {n : ℕ} (μ : Nat.Partition n) :
    IsHomogeneous (schur R μ) n := by
  rw [schur_eq_sum]
  apply (homogeneousSubmodule R n).sum_mem
  intro σ _
  exact (homogeneousSubmodule R n).smul_mem _ (jacobiTrudiTerm_isHomogeneous R μ σ)

end SymmetricFunction
end LeanSF
