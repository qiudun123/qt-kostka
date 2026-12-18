module

public import SymmetricFunctions.BasisCoordinateProjection
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Genuine Lagrange polynomials in an operator equal its actual basis-coordinate projections; cleared projectors retain an inverse-free polynomial expression. -/

@[expose] public section

namespace LeanSF

variable {ι K V : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  [AddCommGroup V] [Module K V]

theorem aeval_lagrange_eq_basisCoordinateProjection (b : Module.Basis ι K V)
    (f : Module.End K V) (eigenvalue : ι → K) (heigenvalue : Function.Injective eigenvalue)
    (hf : ∀ j, f (b j) = eigenvalue j • b j) (i : ι) :
    Polynomial.aeval f (Lagrange.basis Finset.univ eigenvalue i) = basisCoordinateProjection b i := by
  apply b.ext
  intro j
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (hf j), basisCoordinateProjection_basis]
  by_cases hji : j = i
  · subst j
    rw [Lagrange.eval_basis_self heigenvalue.injOn (Finset.mem_univ i), one_smul, ite_eq_left rfl]
  · rw [Lagrange.eval_basis_of_ne (Ne.symm hji) (Finset.mem_univ j), zero_smul,
      ite_eq_right hji]

theorem aeval_cleared_eq_basisCoordinateProjection (b : Module.Basis ι K V)
    (f : Module.End K V) (eigenvalue : ι → K)
    (hf : ∀ j, f (b j) = eigenvalue j • b j) (i : ι) :
    Polynomial.aeval f (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (eigenvalue j))) =
      (∏ j ∈ Finset.univ.erase i, (eigenvalue i - eigenvalue j)) • basisCoordinateProjection b i := by
  apply b.ext
  intro j
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (hf j), LinearMap.smul_apply,
    basisCoordinateProjection_basis]
  by_cases hji : j = i
  · subst j
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ite_true]
  · have hz : (∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (eigenvalue k))).eval (eigenvalue j) = 0 := by
      rw [Polynomial.eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
    rw [hz, zero_smul, ite_eq_right hji, smul_zero]

theorem simpleSpectrum_differenceProduct_ne_zero (eigenvalue : ι → K) (heigenvalue : Function.Injective eigenvalue) (i : ι) :
    (∏ j ∈ Finset.univ.erase i, (eigenvalue i - eigenvalue j)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro he
  exact (Finset.mem_erase.mp hj).1 (heigenvalue he).symm

theorem basisCoordinateProjection_eq_of_eigenbases (b c : Module.Basis ι K V)
    (f : Module.End K V) (eigenvalue : ι → K) (heigenvalue : Function.Injective eigenvalue)
    (hb : ∀ j, f (b j) = eigenvalue j • b j) (hc : ∀ j, f (c j) = eigenvalue j • c j) (i : ι) :
    basisCoordinateProjection b i = basisCoordinateProjection c i :=
  (aeval_lagrange_eq_basisCoordinateProjection b f eigenvalue heigenvalue hb i).symm.trans
    (aeval_lagrange_eq_basisCoordinateProjection c f eigenvalue heigenvalue hc i)

end LeanSF
