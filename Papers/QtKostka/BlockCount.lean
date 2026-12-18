module

public import Papers.QtKostka.BlockProduct

/-!
# Counting all admissible exponents

We telescope from the last block of an initial segment. The proof
works in a commutative monoid, so one can also use it for polynomial
identities without assuming the factors are invertible.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- Telescope the consecutive block endpoints, without any cancellation. -/
theorem prod_over_blocks (hα : IsWeakComposition n α) {M : Type*} [CommMonoid M]
    (f : ℕ → M) (g : Fin k → M) (h₀ : f 0 = 1)
    (h : ∀ a, g a * f (n - blockEnd α a) = f (n - blockStart α a)) :
    ∏ a, g a = f n := by
  have aux (s : Finset (Fin k)) (hs : ∀ a ∈ s, ∀ b, b < a → b ∈ s) :
      (∏ a ∈ s, g a) * f (n - ∑ a ∈ s, α a) = f n := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert a s hl ih =>
      have ha : a ∉ s := fun h => (hl a h).false
      have he : s = Finset.Iio a := by
        ext b
        rw [Finset.mem_Iio]
        exact ⟨hl b, fun hb => (Finset.mem_insert.mp
          (hs a (Finset.mem_insert_self _ _) b hb)).resolve_left hb.ne⟩
      have hp : ∑ b ∈ s, α b = blockStart α a := by rw [he, blockStart]
      have hq : ∑ b ∈ insert a s, α b = blockEnd α a := by
        rw [Finset.sum_insert ha, hp, blockEnd_eq, add_comm]
      have ht : ∀ b ∈ s, ∀ c, c < b → c ∈ s := by
        rw [he]
        exact fun _ hb _ hc => Finset.mem_Iio.mpr (hc.trans (Finset.mem_Iio.mp hb))
      rw [hq, Finset.prod_insert ha, mul_comm (g a), mul_assoc, h, ← hp]
      exact ih ht
  have he := aux Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  rwa [show ∑ a, α a = n from hα, Nat.sub_self, h₀, mul_one] at he

/-- The two equivalent ambient sizes for the binomial factor of block a. -/
theorem block_length_add_bound (hα : IsWeakComposition n α) (a : Fin k) :
    α a + (n - blockEnd α a) = n - blockStart α a := by
  have ht := blockEnd_le hα a
  rw [blockEnd_eq] at *
  omega

/-- The product of the binomial counts includes all the zero parts. -/
theorem card_admissible_prod (hα : IsWeakComposition n α) :
    Fintype.card (Admissible n α) = ∏ a, (n - blockStart α a).choose (α a) := by
  rw [Fintype.card_congr (digitBlocksEquiv hα)]
  unfold DigitBlocks
  rw [Fintype.card_pi]
  simp only [card_blockSequence, block_length_add_bound hα]

/-- Cancellation-free factorial identity for one block. -/
theorem block_choose_factorial (hα : IsWeakComposition n α) (a : Fin k) :
    (n - blockStart α a).choose (α a) * (α a).factorial * (n - blockEnd α a).factorial =
      (n - blockStart α a).factorial := by
  rw [← block_length_add_bound hα a]
  simpa only [Nat.add_sub_cancel_left] using Nat.choose_mul_factorial_mul_factorial
    (Nat.le_add_right (α a) (n - blockEnd α a))

/-- Factorial quotient for the size of every individual block. -/
theorem block_choose_div (hα : IsWeakComposition n α) (a : Fin k) :
    (n - blockStart α a).choose (α a) =
      (n - blockStart α a).factorial / ((α a).factorial * (n - blockEnd α a).factorial) := by
  apply Nat.eq_div_of_mul_eq_right (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  rw [mul_comm, ← mul_assoc, block_choose_factorial hα]

/-- The counts of all blocks telescope to n factorial after clearing denominators. -/
theorem card_admissible_mul (hα : IsWeakComposition n α) :
    Fintype.card (Admissible n α) * ∏ a, (α a).factorial = n.factorial := by
  rw [card_admissible_prod hα, ← Finset.prod_mul_distrib]
  exact prod_over_blocks hα Nat.factorial _ rfl (block_choose_factorial hα)

/-- Cardinality of the admissible set, in multinomial form. -/
theorem card_admissible (hα : IsWeakComposition n α) :
    Fintype.card (Admissible n α) = n.factorial / ∏ a, (α a).factorial := by
  apply Nat.eq_div_of_mul_eq_right (Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _)
  rw [mul_comm, card_admissible_mul hα]

/-- The same multinomial count for actual words of fixed content. -/
theorem card_contentWords (hα : IsWeakComposition n α) :
    Fintype.card (ContentWords n α) = n.factorial / ∏ a, (α a).factorial :=
  (card_admissible_eq_words hα).symm.trans (card_admissible hα)

end LeanSF.QtKostka
