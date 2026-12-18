module

public import Papers.QtKostka.TransposeContent
public import Papers.QtKostka.ExchangePairing

/-!
# Transposed and switched tableau terms

The ambient change of variable for the moving terms requires no
global separation. Zero extension removes the nonstandard terms on
both sides before restriction back to the standard tableaux.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- Adjacent exchanges act on the labels, whereas transpose acts on the boxes. -/
theorem transposeWord_adjacent (lam : Nat.Partition n) (i : Fin (n-1)) (T : StandardWord n) :
    adjacentWord i (transposeWord lam T) = transposeWord lam (adjacentWord i T) := rfl

/-- The transposed operator on functions of the original tableau has reversed inputs. -/
theorem transposeOperator_apply (i : Fin (n-1)) (w : TableauSpace lam.conjugate) (x : SYT lam) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    transposeFunction lam (tableauOperator lam.conjugate i w) x =
      exchange (tau n) (tableauValue lam x.val (largeLetter i))
        (tableauValue lam x.val (smallLetter i)) (transposeFunction lam w x)
        (extendTableau lam (transposeFunction lam w) (adjacentWord i x.val)) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  change tableauOperator lam.conjugate i w (transposeSYT lam x) = _
  rw [tableauOperator_apply, exchange_transpose, ← extendTableau_transpose]
  rfl

/-- Switched contributions agree after reversing the two arguments and transposing. -/
theorem tableau_sum_switched (i : Fin (n-1)) (f g : TableauSpace lam) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    (∑ x : SYT lam, moveWeight (tau n) (tableauValue lam x.val (smallLetter i))
        (tableauValue lam x.val (largeLetter i)) *
        extendTableau lam f (adjacentWord i x.val) * g x) =
    ∑ x : SYT lam, f x * (moveWeight (tau n) (tableauValue lam x.val (largeLetter i))
        (tableauValue lam x.val (smallLetter i)) *
        extendTableau lam g (adjacentWord i x.val)) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  have h := sum_switched (tau n) (contentPower lam) (smallLetter i) (largeLetter i)
    (extendTableau lam f) (extendTableau lam g)
  have he : switchLetters (largeLetter i) (smallLetter i) = adjacentWord i := by
    unfold adjacentWord switchLetters
    rw [Equiv.swap_comm]
  rw [he] at h
  refine Eq.trans ?_ (h.trans (Eq.symm ?_))
  · apply Fintype.sum_of_injective (fun x : SYT lam => x.val) Subtype.val_injective
    · intro T ht
      have hn : ¬ TableauStandard lam T := fun hs => ht ⟨⟨T,hs⟩,rfl⟩
      rw [extendTableau_off g hn, mul_zero]
    · intro x
      rw [extendTableau_on]
      rfl
  · apply Fintype.sum_of_injective (fun x : SYT lam => x.val) Subtype.val_injective
    · intro T ht
      have hn : ¬ TableauStandard lam T := fun hs => ht ⟨⟨T,hs⟩,rfl⟩
      rw [extendTableau_off f hn, zero_mul]
    · intro x
      rw [extendTableau_on]
      rfl

end LeanSF.QtKostka
