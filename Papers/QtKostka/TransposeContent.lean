module

public import Papers.QtKostka.TransposeTableau

/-!
# The contents under transposition

Simultaneous inversion of the content powers, up to a common factor,
reverses the order of the two arguments of each local coefficient.
All cancellations are justified using separation on standard tableaux.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The shifts are complementary, with total twice the size of the diagram. -/
theorem contentIndex_transpose (lam : Nat.Partition n) (a : Fin n) :
    contentIndex lam a + contentIndex lam.conjugate (transposePosition lam a) = 2 * n := by
  have ha := contentIndex_add lam a
  have hb := contentIndex_add lam.conjugate (transposePosition lam a)
  rw [(transposePosition_spec lam a).1, (transposePosition_spec lam a).2] at hb
  omega

/-- The product of corresponding content values is independent of the label. -/
theorem tableauValue_transpose (x : SYT lam) (a : Fin n) :
    tableauValue lam x.val a * tableauValue lam.conjugate (transposeSYT lam x).val a =
      tau n ^ (2*n) := by
  rw [tableauValue_apply, tableauValue_apply, ← pow_add]
  exact congrArg (fun j => tau n ^ j) (contentIndex_transpose lam (x.val.symm a))

/-- Reciprocal pairs have reversed local coefficients. -/
theorem stay_reciprocal {K : Type*} [Field K] (t : K) {a b c d : K}
    (hab : a ≠ b) (hcd : c ≠ d) (he : a * c = b * d) :
    stay t c d = stay t b a := by
  rw [stay, stay, div_eq_div_iff (sub_ne_zero.mpr hcd.symm) (sub_ne_zero.mpr hab)]
  linear_combination (t-1) * he

/-- Local update on the transpose, evaluated at a standard tableau. -/
theorem exchange_transpose (x : SYT lam) (i : Fin (n-1)) (s t : ColorField n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    exchange (tau n) (tableauValue lam.conjugate (transposeSYT lam x).val (smallLetter i))
        (tableauValue lam.conjugate (transposeSYT lam x).val (largeLetter i)) s t =
      exchange (tau n) (tableauValue lam x.val (largeLetter i))
        (tableauValue lam x.val (smallLetter i)) s t := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  dsimp only
  have hs := stay_reciprocal (tau n) (x.property.adjacent_ne i)
    ((transposeSYT lam x).property.adjacent_ne i)
    ((tableauValue_transpose x _).trans (tableauValue_transpose x _).symm)
  rw [exchange, exchange, moveWeight, moveWeight, hs]

/-- Reindex a tableau function by the explicit transpose bijection. -/
noncomputable def transposeFunction (lam : Nat.Partition n) :
    TableauSpace lam.conjugate ≃ₗ[ColorField n] TableauSpace lam where
  toFun f x := f (transposeSYT lam x)
  invFun f x := f ((transposeSYT lam).symm x)
  left_inv f := funext fun x => congrArg f ((transposeSYT lam).apply_symm_apply x)
  right_inv f := funext fun x => congrArg f ((transposeSYT lam).symm_apply_apply x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Zero extension respects transposition even at nonstandard inputs. -/
theorem extendTableau_transpose (w : TableauSpace lam.conjugate) (T : StandardWord n) :
    extendTableau lam.conjugate w (transposeWord lam T) =
      extendTableau lam (transposeFunction lam w) T := by
  by_cases h : TableauStandard lam T
  · exact (extendTableau_on w (transposeSYT lam ⟨T,h⟩)).trans
      (extendTableau_on (transposeFunction lam w) ⟨T,h⟩).symm
  rw [extendTableau_off w (mt (transposeWord_standard lam T).mpr h),
    extendTableau_off _ h]

end LeanSF.QtKostka
