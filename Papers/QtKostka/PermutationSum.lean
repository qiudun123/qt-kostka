module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Perm
public import SymmetricFunctions.Core.Algebra
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Papers.QtKostka.ColorParity

/-!
# Sums over fillings of content one

A permutation sends a position in the word to its entry. Thus the inverse
permutation gives the position of a specified entry. The summation argument
works for any values assigned to positions and any field of characteristic
two. Distinctness of those values will be needed only for interpolation.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial FunctionSpace

variable {n : ℕ}

/-- A strictly increasing sequence of natural numbers dominates its zero-based indices. -/
theorem orderEmbedding_index_le (b : Fin n ↪o ℕ) (i : Fin n) : i.val ≤ b i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      exact Nat.succ_le_of_lt (ih.trans_lt (b.strictMono Fin.castSucc_lt_succ))

/-- The minimum sum of distinct exponents is the staircase size. -/
theorem staircase_le_sum {e : Fin n → ℕ} (he : Function.Injective e) :
    n.choose 2 ≤ ∑ i, e i := by
  let s := Finset.univ.image e
  have hc : s.card = n := by
    rw [Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
  calc
    _ = ∑ i : Fin n, i.val := by
      simp only [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id,
        Nat.choose_two_right]
    _ ≤ ∑ i : Fin n, s.orderEmbOfFin hc i :=
      Finset.sum_le_sum fun i _ => orderEmbedding_index_le _ i
    _ = ∑ j ∈ s, j := by
      have he := (Finset.sum_map Finset.univ (s.orderEmbOfFin hc).toEmbedding (fun j => j)).symm
      rw [Finset.map_orderEmbOfFin_univ] at he
      exact he
    _ = ∑ i, e i := Finset.sum_image he.injOn

/-- A monomial of degree below the staircase has two equal exponents. -/
theorem repeated_exponent {e : Fin n → ℕ} (he : (∑ i, e i) < n.choose 2) :
    ∃ i j, i < j ∧ e i = e j := by
  have h : ¬Function.Injective e := fun hi => he.not_ge (staircase_le_sum hi)
  obtain ⟨i, j, hsame, hne⟩ := Function.not_injective_iff.mp h
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨i, j, hlt, hsame⟩
  · exact ⟨j, i, hlt, hsame.symm⟩

/-- A reading word in which each of the labels occurs exactly once. -/
abbrev StandardWord (n : ℕ) := Equiv.Perm (Fin n)

/-- Interchanging the two letters acts on values, leaving positions fixed. -/
def switchLetters (i j : Fin n) (T : StandardWord n) : StandardWord n :=
  T.trans (Equiv.swap i j)

/-- A transposition of two different letters has no fixed word. -/
theorem switchLetters_ne {i j : Fin n} (h : i ≠ j) (T : StandardWord n) :
    switchLetters i j T ≠ T := by
  intro e
  have he := DFunLike.congr_fun e (T.symm i)
  simp only [switchLetters, Equiv.trans_apply, Equiv.apply_symm_apply,
    Equiv.swap_apply_left] at he
  exact h he.symm

/-- Swapping letters is involutive. -/
theorem switchLetters_twice (i j : Fin n) (T : StandardWord n) :
    switchLetters i j (switchLetters i j T) = T := by
  apply Equiv.ext
  intro k
  exact Equiv.swap_apply_self i j (T k)

variable {K : Type*}

/-- Each variable gets the value at the position of its letter. -/
def wordCoordinates (x : Fin n → K) (T : StandardWord n) (i : Fin n) : K := x (T.symm i)

/-- Swapping two labels exchanges exactly those coordinates. -/
theorem wordCoordinates_switch (x : Fin n → K) (T : StandardWord n) (i j k : Fin n) :
    wordCoordinates x (switchLetters i j T) k = wordCoordinates x T (Equiv.swap i j k) := by
  rfl

variable [Field K]

/-- A swap at equal exponents preserves the monomial value. -/
theorem monomial_switch (x : Fin n → K) (T : StandardWord n) (e : Fin n → ℕ)
    {i j : Fin n} (h : e i = e j) :
    (∏ k, wordCoordinates x (switchLetters i j T) k ^ e k) =
      ∏ k, wordCoordinates x T k ^ e k := by
  apply Fintype.prod_equiv (Equiv.swap i j)
  intro k
  rw [wordCoordinates_switch]
  have he : e k = e (Equiv.swap i j k) := by
    rw [Equiv.swap_apply_def]
    split_ifs with hi hj
    · exact hi ▸ h
    · exact hj ▸ h.symm
    · rfl
  rw [← he]

/-- In characteristic two, monomials of degree below the staircase sum to zero. -/
theorem sum_monomial_words [CharP K 2] (x : Fin n → K) (e : Fin n → ℕ)
    (he : (∑ i, e i) < n.choose 2) :
    (∑ T : StandardWord n, ∏ i, wordCoordinates x T i ^ e i) = 0 := by
  obtain ⟨i, j, hij, h⟩ := repeated_exponent he
  apply Finset.sum_involution (fun T _ => switchLetters i j T)
  · intro T _
    rw [monomial_switch x T e h]
    exact CharTwo.add_self_eq_zero _
  · exact fun T _ _ => switchLetters_ne hij.ne T
  · exact fun _ _ => Finset.mem_univ _
  · exact fun T _ => switchLetters_twice i j T

/-- A polynomial of total degree less than the staircase sums to zero on the orbit. -/
theorem sum_polynomial_words [CharP K 2] (x : Fin n → K) (p : MvPolynomial (Fin n) K)
    (hp : p.totalDegree < n.choose 2) :
    (∑ T : StandardWord n, eval (wordCoordinates x T) p) = 0 := by
  rw [p.as_sum]
  simp only [map_sum, eval_monomial]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he => ?_
  have hd := (le_totalDegree he).trans_lt hp
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hd
  simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [← Finset.mul_sum, sum_monomial_words x e hd, mul_zero]

end LeanSF.QtKostka
