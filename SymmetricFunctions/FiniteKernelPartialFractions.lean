module

public import Mathlib.LinearAlgebra.Lagrange

/-! Actual cleared partial fractions for finite Macdonald difference weights. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {K ι : Type*} [Field K] [DecidableEq ι]

noncomputable def differenceWeight (s : Finset ι) (u : ι → K) (b : K) (i : ι) : K :=
  ∏ j ∈ s.erase i, (u i - b * u j) / (u i - u j)

theorem nodal_eval_mul_weight (s : Finset ι) (u : ι → K) (b : K) (i : ι) (hi : i ∈ s) :
    (Lagrange.nodal s (fun j => b * u j)).eval (u i) * Lagrange.nodalWeight s u i =
      (1 - b) * u i * differenceWeight s u b i := by
  rw [Lagrange.eval_nodal, ← Finset.mul_prod_erase s (fun j => u i - b * u j) hi]
  simp only [differenceWeight, Lagrange.nodalWeight, div_eq_mul_inv, Finset.prod_mul_distrib]
  ring

theorem nodal_difference_partial_fractions (s : Finset ι) (u : ι → K) (b : K)
    (hu : Set.InjOn u s) :
    Lagrange.nodal s (fun j => b * u j) = Lagrange.nodal s u +
      ∑ i ∈ s, Polynomial.C ((1 - b) * u i * differenceWeight s u b i) *
        Lagrange.nodal (s.erase i) u := by
  have hd : (Lagrange.nodal s (fun j => b * u j) - Lagrange.nodal s u).degree < s.card := by
    simpa only [Lagrange.degree_nodal] using Polynomial.degree_sub_lt_left
      (p := Lagrange.nodal s (fun j => b * u j)) (q := Lagrange.nodal s u)
      (by simp only [Lagrange.degree_nodal])
      (Lagrange.nodal_ne_zero (s := s) (v := fun j => b * u j))
      ((Lagrange.nodal_monic (s := s) (v := fun j => b * u j)).leadingCoeff.trans
        (Lagrange.nodal_monic (s := s) (v := u)).leadingCoeff.symm)
  have h := Lagrange.eq_interpolate (s := s) (v := u) hu hd
  apply sub_eq_iff_eq_add'.mp
  calc
    _ = Lagrange.interpolate s u (fun i =>
      (Lagrange.nodal s (fun j => b * u j) - Lagrange.nodal s u).eval (u i)) := h
    _ = _ := by
      rw [Lagrange.interpolate_apply]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Polynomial.eval_sub, Lagrange.eval_nodal_at_node hi, sub_zero,
        Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi, ← Lagrange.nodal_erase_eq_nodal_div hi]
      rw [← mul_assoc, ← Polynomial.C_mul, nodal_eval_mul_weight s u b i hi]

end LeanSF.FiniteKernel
