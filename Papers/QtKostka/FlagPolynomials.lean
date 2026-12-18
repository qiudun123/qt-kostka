module

public import Papers.QtKostka.ColumnSelection

/-!
# The two polynomials of a column selection

The first has ordinary monomials and the second has block monomials
with coefficient one on each distinct rearrangement. Each contribution
is multiplied by the power of the root specified by the column color.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n : ℕ} {lam : Nat.Partition n}

/-- The ordinary monomial part of a column index, zero on type U. -/
noncomputable def lowerPart : ColumnIndex lam → MvPolynomial (Fin n) (ColorField n)
  | .inl e => ∏ i, X i ^ (e.val i).val
  | .inr _ => 0

/-- The block monomial part of a column index, zero on type L. -/
noncomputable def upperPart : ColumnIndex lam → MvPolynomial (Fin n) (ColorField n)
  | .inl _ => 0
  | .inr e => blockMonomial (ColorField n) e

/-- The first polynomial in (83). -/
noncomputable def lowerPolynomial (S : Finset (TableColumn lam)) :
    MvPolynomial (Fin n) (ColorField n) :=
  ∑ p ∈ S, C (colorPower p.2) * lowerPart p.1

/-- The second polynomial in (83). -/
noncomputable def upperPolynomial (S : Finset (TableColumn lam)) :
    MvPolynomial (Fin n) (ColorField n) :=
  ∑ p ∈ S, C (colorPower p.2) * upperPart p.1

/-- The values of the L polynomial at the full set of standard fillings. -/
noncomputable def lowerValues (μ : Nat.Partition n) (S : Finset (TableColumn lam))
    (T : StandardWord n) : ColorField n :=
  eval (coordinates μ T) (lowerPolynomial S)

/-- The values of the U polynomial at the same coordinates. -/
noncomputable def upperValues (μ : Nat.Partition n) (S : Finset (TableColumn lam))
    (T : StandardWord n) : ColorField n :=
  eval (coordinates μ T) (upperPolynomial S)

/-- The L contribution as a function before choosing a color. -/
noncomputable def lowerVector (μ : Nat.Partition n) :
    ColumnIndex lam → StandardWord n → ColorField n
  | .inl e => blockValue μ e
  | .inr _ => 0

/-- The U contribution as a function before choosing a color. -/
noncomputable def upperVector (μ : Nat.Partition n) :
    ColumnIndex lam → StandardWord n → ColorField n
  | .inl _ => 0
  | .inr e => blockValue μ e

/-- Sum the values contributed separately by each L column. -/
theorem lowerValues_sum (μ : Nat.Partition n) (S : Finset (TableColumn lam)) :
    lowerValues μ S = ∑ p ∈ S, colorPower p.2 • lowerVector μ p.1 := by
  funext T
  rw [lowerValues, lowerPolynomial, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  rintro ⟨e | e, z⟩ _ <;>
    simp only [map_mul, eval_C, lowerPart, lowerVector, Pi.smul_apply, smul_eq_mul,
      blockValue, blockMonomial_ones, map_zero, Pi.zero_apply]

/-- Sum the values contributed separately by each U column. -/
theorem upperValues_sum (μ : Nat.Partition n) (S : Finset (TableColumn lam)) :
    upperValues μ S = ∑ p ∈ S, colorPower p.2 • upperVector μ p.1 := by
  funext T
  rw [upperValues, upperPolynomial, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  rintro ⟨e | e, z⟩ _ <;>
    simp only [map_mul, eval_C, upperPart, upperVector, Pi.smul_apply, smul_eq_mul,
      blockValue, map_zero, Pi.zero_apply]

/-- Explicit coefficients at every allowable ordinary monomial. -/
theorem lowerValues_by_index (μ : Nat.Partition n) {S : Finset (TableColumn lam)}
    {s : ℤ} (hs : S ⊆ lowColumns lam s) :
    lowerValues μ S = ∑ e ∈ lowAdmissible n (s-1) (onesContent n),
        columnCoefficient S (.inl e) • blockValue μ e := by
  rw [lowerValues_sum, sum_by_columnType hs]
  simp only [lowerVector, smul_zero, Finset.sum_const_zero, add_zero]

/-- Explicit coefficients at every allowable block monomial. -/
theorem upperValues_by_index (μ : Nat.Partition n) {S : Finset (TableColumn lam)}
    {s : ℤ} (hs : S ⊆ lowColumns lam s) :
    upperValues μ S = ∑ e ∈ lowAdmissible n s (partitionRow lam.conjugate),
        columnCoefficient S (.inr e) • blockValue μ e := by
  rw [upperValues_sum, sum_by_columnType hs]
  simp only [upperVector, smul_zero, Finset.sum_const_zero, zero_add]

end LeanSF.QtKostka
