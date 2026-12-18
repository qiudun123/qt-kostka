module

public import Papers.QtKostka.SquareTableaux
public import Papers.QtKostka.SquareWitness
import Mathlib.Tactic.FinCases

/-!
# The counterexample in the supplementary Yamanouchi comparison

The odd words and the Yamanouchi words give different sets and
different polynomials. The tie at degree two is resolved by the
certificate for 1221, using the full incidence table.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- The unique degree-four entry has a tableau of the corresponding cocharge. -/
theorem odd_2211 : OddFilling (Nat.Partition.indiscrete 4) (enum22 0) := by
  apply (oddFilling_of_unique_degree _ ?_).mpr
  · exact ⟨squareSecond,squareTableaux_cocharge.2.trans (enum22_degree 0).symm⟩
  intro w hw
  obtain ⟨i,rfl⟩ := enum22.surjective w
  rw [enum22_degree,enum22_degree] at hw
  apply enum22.injective.eq_iff.mpr
  revert hw
  fin_cases i <;> decide

/-- Exactly two words are odd by the general bijection and the tableau enumeration. -/
theorem square_odd_card :
    (oddWords squareShape (Nat.Partition.indiscrete 4)).card = 2 := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (oddTableauEquiv _ _), ← Finset.card_univ,
    squareTableaux_univ,Finset.card_pair squareTableaux_ne]

/-- The two odd words, including the original incidence test for the tied degree. -/
theorem square_odd_set :
    oddWords squareShape (Nat.Partition.indiscrete 4) = {enum22 2,enum22 0} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,oddWords,
      Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨odd_1221,odd_2211⟩
  · rw [square_odd_card,Finset.card_pair (enum22.injective.ne (by decide : (2 : Fin 6) ≠ 0))]

/-- The equality of sets in the narrow case fails for this row. -/
theorem square_odd_iff (w : OutputWord squareShape) :
    OddFilling (Nat.Partition.indiscrete 4) w ↔ w = enum22 2 ∨ w = enum22 0 := by
  have h := Finset.ext_iff.mp square_odd_set w
  simpa only [oddWords,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
    Finset.mem_singleton] using h

/-- The suffix condition selects a different set. -/
theorem square_yamanouchi_set :
    (Finset.univ.filter (fun w : OutputWord squareShape => Yamanouchi w.val)) =
      {enum22 1,enum22 0} := by
  ext w
  simp [square_yamanouchi_iff]

/-- The Yamanouchi sum for the single row contains a cubic term. -/
theorem square_yamanouchi_sum :
    ∑ w ∈ Finset.univ.filter (fun w : OutputWord squareShape => Yamanouchi w.val),
      q ^ inversion (Nat.Partition.indiscrete 4) w.val *
        t ^ majorIndex (Nat.Partition.indiscrete 4) w.val = q ^ 3 + q ^ 4 := by
  rw [square_yamanouchi_set,
    Finset.sum_pair (enum22.injective.ne (by decide : (1 : Fin 6) ≠ 0))]
  simp only [(oneRow_statistics _).1,(oneRow_statistics _).2.1,enum22_inv,pow_zero,mul_one]
  rfl

/-- The claimed extension to unrestricted width is false for the actual coefficient. -/
theorem oneRow_counterexample :
    modifiedKostka squareShape (Nat.Partition.indiscrete 4) ≠
      ∑ w ∈ Finset.univ.filter (fun w : OutputWord squareShape => Yamanouchi w.val),
        q ^ inversion (Nat.Partition.indiscrete 4) w.val *
          t ^ majorIndex (Nat.Partition.indiscrete 4) w.val := by
  rw [square_oneRow_kostka,square_yamanouchi_sum]
  intro he
  have h := add_right_cancel he
  have hn : q ^ 2 ≠ 0 := pow_ne_zero _ (parameter_ne_zero 0)
  have heq : q ^ 2 * q = q ^ 2 * 1 := by rw [mul_one,← pow_succ]; exact h.symm
  exact q_pow_ne_one 1 (by decide) ((pow_one q).trans (mul_left_cancel₀ hn heq))

end LeanSF.QtKostka
