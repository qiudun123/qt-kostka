module

public import SymmetricFunctions.ThetaSeries
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
import all Mathlib.RingTheory.OreLocalization.Basic
import all Mathlib.Algebra.MonoidAlgebra.Defs
import Lean.Elab.Tactic.Omega

/-! Finite inversion of the actual alternating elementary Theta transform. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

/--
The finite elementary/complete Theta convolution. The zero coefficient is the identity;
all positive coefficients vanish, including on constant inputs.
-/
theorem thetaElementary_complete_finite_convolution (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (-1 : RationalFunction) ^ i •
      (thetaElementary i * thetaComplete (n - i))) = if n = 0 then 1 else 0 := by
  have he := congrArg theta (elementary_complete_convolution RationalFunction n)
  simp only [map_sum, map_smul, map_mul] at he
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  by_cases hn : n = 0
  · subst n
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
      Nat.sub_self, thetaElementary_zero, thetaComplete_zero, one_mul, ite_true]
  · rw [ite_eq_right hn, map_zero] at he
    rw [ite_eq_right hn]
    exact he

/--
The finite signed elementary Theta transform of a sequence of symmetric functions. Every
coefficient uses only a finite sum.
-/
noncomputable def thetaElementaryAlternatingTransform (f : ℕ → Symmetric) (n : ℕ) : Symmetric :=
  ∑ i ∈ Finset.range (n + 1), (-1 : RationalFunction) ^ i •
    thetaElementary i (f (n - i))

/--
Triangular uniqueness for the finite elementary Theta transform, with no homogeneity or
positive-degree hypothesis.
-/
theorem thetaElementaryAlternatingTransform_injective :
    Function.Injective thetaElementaryAlternatingTransform := by
  intro f g hfg
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := congrFun hfg n
    simp only [thetaElementaryAlternatingTransform, Finset.sum_range_succ',
      pow_zero, one_smul, thetaElementary_zero, Module.End.one_apply, Nat.sub_zero] at he
    have ht : (∑ i ∈ Finset.range n, (-1 : RationalFunction) ^ (i + 1) •
        thetaElementary (i + 1) (f (n - (i + 1)))) =
        ∑ i ∈ Finset.range n, (-1 : RationalFunction) ^ (i + 1) •
          thetaElementary (i + 1) (g (n - (i + 1))) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih (n - (i + 1)) (by have := Finset.mem_range.mp hi; omega)]
    rw [ht] at he
    exact add_left_cancel he

/--
A sequence obtained by complete Theta operators transforms to its initial value in
degree zero and vanishes in positive degrees.
-/
theorem thetaElementaryAlternatingTransform_complete (f : Symmetric) (n : ℕ) :
    thetaElementaryAlternatingTransform (fun m => thetaComplete m f) n =
      if n = 0 then f else 0 := by
  have he := DFunLike.congr_fun (thetaElementary_complete_finite_convolution n) f
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply] at he
  by_cases hn : n = 0
  · rw [ite_eq_left hn, Module.End.one_apply] at he
    rw [ite_eq_left hn]
    exact he
  · rw [ite_eq_right hn, LinearMap.zero_apply] at he
    rw [ite_eq_right hn]
    exact he

/--
Recover the complete Theta sequence from its finite elementary transform. The input may
be any symmetric function.
-/
theorem thetaComplete_eq_of_elementaryAlternatingTransform
    (S : ℕ → Symmetric) (f : Symmetric)
    (hS : ∀ n, thetaElementaryAlternatingTransform S n = if n = 0 then f else 0) (n : ℕ) :
    S n = thetaComplete n f := by
  have he : thetaElementaryAlternatingTransform S =
      thetaElementaryAlternatingTransform (fun m => thetaComplete m f) := by
    funext m
    exact (hS m).trans (thetaElementaryAlternatingTransform_complete f m).symm
  exact congrFun (thetaElementaryAlternatingTransform_injective he) n

end LeanSF.CoefficientField
