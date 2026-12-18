module

public import SymmetricFunctions.DiagonalPairing

/-! Explicit evaluation of a diagonal pairing against a basis vector. -/

@[expose] public section

open Module

namespace LeanSF

theorem diagonalPairing_right_basis {R V ι : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] [Fintype ι] [DecidableEq ι] (b : Basis ι R V) (w : ι → R) (x : V) (j : ι) :
    diagonalPairing b w x (b j) = b.repr x j * w j := by
  classical
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    diagonalPairing_basis, smul_eq_mul]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end LeanSF
