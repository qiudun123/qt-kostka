module

public import Papers.QtKostka.BlockProduct
public import Papers.QtKostka.BlockComplement
public import Papers.QtKostka.ContentMoment

/-!
# The block involution and the common first moment

The order is reversed in each block separately. Paired weights count
exactly the pairs of different letters. This gives a second proof of
the admissible side of the moment calculation, directly by involution.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- Simultaneous reversal and complementation within every block. -/
noncomputable def reverseAdmissible (hα : IsWeakComposition n α) (e : Admissible n α) :
    Admissible n α :=
  (digitBlocksEquiv hα).symm (fun a => reverseBlock (digitBlocksEquiv hα e a))

/-- Each local sequence is literally the one obtained by reversing and complementing. -/
theorem reverseAdmissible_block (hα : IsWeakComposition n α) (e : Admissible n α) (a : Fin k) :
    digitBlocksEquiv hα (reverseAdmissible hα e) a = reverseBlock (digitBlocksEquiv hα e a) := by
  rw [reverseAdmissible, Equiv.apply_symm_apply]

/-- The transformation on admissible vectors is an involution. -/
theorem reverseAdmissible_involutive (hα : IsWeakComposition n α) :
    Function.Involutive (reverseAdmissible hα) := by
  intro e
  apply (digitBlocksEquiv hα).injective
  funext a
  rw [reverseAdmissible_block, reverseAdmissible_block]
  exact reverseBlock_involutive _ _ _

/-- Complementary weights sum to the number of differently colored pairs. -/
theorem admissibleWeight_reverse (hα : IsWeakComposition n α) (e : Admissible n α) :
    admissibleWeight e + admissibleWeight (reverseAdmissible hα e) = mixedPairs α := by
  rw [admissibleWeight_eq_sum hα, admissibleWeight_eq_sum hα, ← Finset.sum_add_distrib,
    mixedPairs_eq hα]
  exact Finset.sum_congr rfl fun a _ => by rw [reverseAdmissible_block, blockWeight_reverse]

/-- The sharper upper bound applies to each weight individually. -/
theorem admissibleWeight_le_mixedPairs (hα : IsWeakComposition n α) (e : Admissible n α) :
    admissibleWeight e ≤ mixedPairs α := by
  rw [← admissibleWeight_reverse hα e]
  exact Nat.le_add_right _ _

/-- The unequal pairs are a subset of all pairs of positions. -/
theorem mixedPairs_le (hα : IsWeakComposition n α) : mixedPairs α ≤ n.choose 2 := by
  rw [← count_unequal (underlyingWord_content hα (Equiv.refl _)), ← Finset.card_filter,
    ← card_positionPairs]
  exact Finset.card_filter_le _ _

/-- The first moment of the weights, obtained by averaging the involution. -/
theorem twice_sum_admissibleWeight (hα : IsWeakComposition n α) :
    2 * (∑ e : Admissible n α, admissibleWeight e) = Fintype.card (Admissible n α) * mixedPairs α := by
  let σ := (reverseAdmissible_involutive hα).toPerm
  calc
    _ = (∑ e, admissibleWeight e) + ∑ e, admissibleWeight (σ e) := by
      rw [two_mul, Equiv.sum_comp]
    _ = ∑ _e : Admissible n α, mixedPairs α := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => admissibleWeight_reverse hα e
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end LeanSF.QtKostka
