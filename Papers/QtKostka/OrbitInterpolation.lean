module

public import Papers.QtKostka.ExchangeAction
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Interpolation on an orbit of distinct points

The triangular product is taken over i < j in increasing letter order.
Its degree in a single variable gives exactly the bound used for the
Artin monomials, also in small characteristic.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n : ℕ} {K : Type*} {x : Fin n → K}

/-- The first changed coordinate of two different words comes from a later one. -/
theorem first_changed_coordinate (hx : Function.Injective x) {S T : StandardWord n}
    (hne : S ≠ T) :
    ∃ i j, (∀ k, k < i → wordCoordinates x S k = wordCoordinates x T k) ∧
      wordCoordinates x S i ≠ wordCoordinates x T i ∧ i < j ∧
      wordCoordinates x S i = wordCoordinates x T j := by
  classical
  let s := Finset.univ.filter fun i => wordCoordinates x S i ≠ wordCoordinates x T i
  have hs : s.Nonempty := by
    by_contra he
    apply hne
    suffices e : S.symm = T.symm from congrArg Equiv.symm e
    apply Equiv.ext
    intro i
    apply hx
    by_contra h
    exact he ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  let i := s.min' hs
  have hi := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hp : ∀ k, k < i → wordCoordinates x S k = wordCoordinates x T k := by
    intro k hk
    by_contra hh
    exact hk.not_ge (Finset.min'_le s k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩))
  let j := T (S.symm i)
  have he : wordCoordinates x S i = wordCoordinates x T j := by
    rw [wordCoordinates, wordCoordinates, show T.symm j = S.symm i from T.symm_apply_apply _]
  refine ⟨i, j, hp, hi, ?_, he⟩
  rcases lt_trichotomy i j with hl | hl | hl
  · exact hl
  · exact (hi (by rw [he, ← hl])).elim
  · exact (hl.ne ((wordCoordinates_injective hx S) ((hp j hl).trans he.symm))).elim

variable [Field K]

/-- The polynomial with one factor per ordered pair of increasing indices. -/
noncomputable def orbitDelta (x : Fin n → K) (T : StandardWord n) :
    MvPolynomial (Fin n) K :=
  ∏ i, ∏ j ∈ Finset.Ioi i, C ((wordCoordinates x T i - wordCoordinates x T j)⁻¹) *
    (X i - C (wordCoordinates x T j))

/-- Expression of the product as the quotient in the proof of Proposition 4.3. -/
theorem orbitDelta_eval (x : Fin n → K) (T S : StandardWord n) :
    evaluateWords x (orbitDelta x T) S =
      ∏ i, ∏ j ∈ Finset.Ioi i, (wordCoordinates x S i - wordCoordinates x T j) /
        (wordCoordinates x T i - wordCoordinates x T j) := by
  simp only [evaluateWords_apply, orbitDelta, map_prod, map_sub, map_mul, eval_X, eval_C,
    div_eq_mul_inv, mul_comm]

/-- Exact Kronecker interpolation, including the empty word. -/
theorem orbitDelta_value (hx : Function.Injective x) (T S : StandardWord n) :
    evaluateWords x (orbitDelta x T) S = if S = T then 1 else 0 := by
  rw [orbitDelta_eval]
  by_cases h : S = T
  · subst S
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
    exact div_self (sub_ne_zero.mpr ((wordCoordinates_injective hx T).ne
      (Finset.mem_Ioi.mp hj).ne))
  · rw [ite_eq_right h]
    obtain ⟨i, j, _, _, hl, he⟩ := first_changed_coordinate hx h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_Ioi.mpr hl)
    rw [he, sub_self, zero_div]

/-- Each occurrence of a specified variable is in a pair starting with its index. -/
theorem orbitDelta_degreeOf (x : Fin n → K) (T : StandardWord n) (k : Fin n) :
    (orbitDelta x T).degreeOf k < n - k.val := by
  unfold orbitDelta
  apply lt_of_le_of_lt (degreeOf_prod_le k _ _)
  calc
    _ ≤ ∑ i : Fin n, if k = i then (Finset.Ioi i).card else 0 := by
      refine Finset.sum_le_sum fun i _ => (degreeOf_prod_le k _ _).trans ?_
      by_cases he : k = i
      · subst i
        rw [ite_eq_left rfl]
        calc
          _ ≤ ∑ _j ∈ Finset.Ioi k, (1 : ℕ) := by
            refine Finset.sum_le_sum fun j _ => (degreeOf_C_mul_le _ _ _).trans ?_
            exact (degreeOf_sub_le _ _ _).trans (by rw [degreeOf_X_self, degreeOf_C]; decide)
          _ = _ := by simp
      · rw [ite_eq_right he]
        apply le_of_eq
        refine Finset.sum_eq_zero fun j _ => Nat.eq_zero_of_le_zero ?_
        apply (degreeOf_C_mul_le _ _ _).trans
        exact (degreeOf_sub_le _ _ _).trans (by rw [degreeOf_X_of_ne he, degreeOf_C]; decide)
    _ < _ := by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ k), Fin.card_Ioi]
      omega

/-- Actual surjectivity of the polynomial evaluation map, by summing the products. -/
theorem evaluateWords_surjective (hx : Function.Injective x) :
    Function.Surjective (evaluateWords x) := by
  intro f
  refine ⟨∑ T, f T • orbitDelta x T, ?_⟩
  funext S
  simp [map_sum, map_smul, Finset.sum_apply, orbitDelta_value hx]

end LeanSF.QtKostka
