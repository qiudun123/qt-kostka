module

public import Papers.QtKostka.BlockSequence

/-!
# Reversal and complementation in a block

The involution respects zero bounds and empty intervals. In each pair,
the weight lost in one member is exactly the weight gained in the other.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {a b : ℕ}

/-- Reverse a block and subtract its entries from the common upper bound. -/
def reverseBlock (v : BlockSequence a b) : BlockSequence a b :=
  ⟨fun i => ⟨b - (v.val i.rev).val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩,
    fun _ _ h => Nat.sub_le_sub_left (v.property (Fin.rev_le_rev.mpr h)) _⟩

/-- Reversing and complementing a second time recovers the original block. -/
theorem reverseBlock_involutive (a b : ℕ) :
    Function.Involutive (reverseBlock (a := a) (b := b)) := by
  intro v
  apply Subtype.ext
  funext i
  apply Fin.ext
  change b - (b - (v.val i.rev.rev).val) = (v.val i).val
  rw [Fin.rev_rev]
  omega

/-- Each digit contributes the same total when paired with its reverse. -/
theorem blockWeight_reverse (v : BlockSequence a b) :
    blockWeight v + blockWeight (reverseBlock v) = a * b := by
  rw [blockWeight, blockWeight, ← Equiv.sum_comp Fin.revPerm (fun i => (v.val i).val),
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin a, b := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (v.val i.rev).val + (b - (v.val i.rev).val) = b
      omega
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end LeanSF.QtKostka
