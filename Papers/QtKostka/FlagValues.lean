module

public import Papers.QtKostka.FlagPolynomials

/-!
# Flag vanishing and the two polynomials

Every refinement gives the same value on a U line. The largest descent
set among its refinements is attained by decreasing standardization.
This is needed in the reverse direction of the vanishing equivalence.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {lam μ : Nat.Partition n} {D : Finset (Fin n)}
  {S : Finset (TableColumn lam)}

/-- Each L row is given by the first polynomial evaluated on its standard filling. -/
theorem lineValue_lower (μ : Nat.Partition n) (S : Finset (TableColumn lam))
    (T : StandardWord n) :
    lineValue μ S (.inr (.inl T)) = lowerValues μ S T := by
  rw [lineValue_sum, lowerValues_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  rintro ⟨e | e,z⟩ _
  · rw [tableResidues, placementValue_standard, lowerVector, Pi.smul_apply,
      smul_eq_mul, coloredBlock_ones]
  · rw [tableResidues, lowerVector, smul_zero]
    rfl

/-- Each U row is given by the second polynomial evaluated on any refinement. -/
theorem lineValue_upper (μ : Nat.Partition n) (S : Finset (TableColumn lam))
    {y : UpperWord lam} {T : StandardWord n}
    (h : IsRefinement (partitionRow lam.conjugate) y.val T) :
    lineValue μ S (.inr (.inr y)) = upperValues μ S T := by
  rw [lineValue_sum, upperValues_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  rintro ⟨e | e,z⟩ _
  · rw [tableResidues, upperVector, smul_zero]
    rfl
  · rw [tableResidues, placementValue_block μ h, upperVector, Pi.smul_apply, smul_eq_mul]

/-- In particular, the choice of a refinement has no effect on the U value. -/
theorem upperValues_independent (μ : Nat.Partition n) (S : Finset (TableColumn lam))
    {y : UpperWord lam} {T U : StandardWord n}
    (ht : IsRefinement (partitionRow lam.conjugate) y.val T)
    (hu : IsRefinement (partitionRow lam.conjugate) y.val U) :
    upperValues μ S T = upperValues μ S U :=
  (lineValue_upper μ S (y := y) ht).symm.trans (lineValue_upper μ S (y := y) hu)

/-- Lemma 5.10(1), without any restriction on costs or the choice of descent set. -/
theorem higherFlags_iff_values :
    HigherFlags μ D S ↔ ∀ T : StandardWord n, descentKey D < descentKey (descents μ T) →
      lowerValues μ S T = 0 ∧ upperValues μ S T = 0 := by
  constructor
  · intro h T ht
    have ha := rows_total lam.conjugate
    let y : UpperWord lam := ⟨underlyingWord ha T, underlyingWord_content ha T⟩
    have hr : IsRefinement (partitionRow lam.conjugate) y.val T := underlyingWord_refines ha T
    rw [← lineValue_lower, ← lineValue_upper μ S (y := y) hr]
    refine ⟨h (.inl T) ?_, h (.inr y) ?_⟩
    · rwa [lineSet, weakDescents_standard]
    · exact ht.trans_le (descentKey_mono (refinement_descents μ hr).2)
  · intro h v hv
    cases v with
    | inl T =>
      rw [lineSet, weakDescents_standard] at hv
      rw [lineValue_lower]
      exact (h T hv).1
    | inr y =>
      rw [lineValue_upper μ S (y := y) (reverseStandardize_refines y.property)]
      exact (h _ (by rw [descents_reverseStandardize]; exact hv)).2

end LeanSF.QtKostka
