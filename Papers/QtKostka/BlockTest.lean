module

public import Papers.QtKostka.ElementaryExpansion
public import Papers.QtKostka.FillingNormalization

/-!
# The monomial tests for the two signed alphabets

Use an alphabet of size n and test the exponent of the conjugate
partition with zero padding. A complete basis vector, after virtual
negation, gives an elementary product up to a unit. Its coefficient
matrix is triangular by the two Kostka counts.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {μ ν : Nat.Partition n}

/-- A partition content on the common alphabet of size n. -/
def rowVector (lam : Nat.Partition n) (a : Fin n) : ℕ := partitionPaddedRow lam a

/-- The full alphabet includes all its positive rows. -/
theorem rowVector_padded (lam : Nat.Partition n) : PaddedContent lam (rowVector lam) :=
  ⟨partitionLength_le_degree lam,fun _ => rfl⟩

/-- The matrix of unsigned coefficients, indexed by the original untransposed shapes. -/
noncomputable def blockTest (n : ℕ) : Matrix (Nat.Partition n) (Nat.Partition n) ℕ :=
  fun ν lam => Fintype.card (StrictWords n (rowVector ν.conjugate) (partitionRow lam))

/-- Split the coefficient into the two tableau counts with the zero padding removed. -/
theorem blockTest_eq (ν lam : Nat.Partition n) :
    blockTest n ν lam = ∑ ρ : Nat.Partition n,
      kostkaCount ρ (partitionRow ν.conjugate) * kostkaCount ρ.conjugate (partitionRow lam) := by
  unfold blockTest
  rw [card_strictWords_general (rows_total lam)]
  apply Finset.sum_congr rfl
  intro ρ _
  exact congrArg (· * _) (Fintype.card_congr (padTableau (rowVector_padded ν.conjugate) ρ).symm)

/-- Diagonal coefficient of the elementary product. -/
theorem blockTest_self (ν : Nat.Partition n) : blockTest n ν ν = 1 := by
  rw [blockTest_eq]
  refine Eq.trans ?_ (kostka_conjugate_sum ν.conjugate)
  apply Finset.sum_congr rfl
  intro ρ _
  exact congrArg (fun τ => kostkaCount ρ (partitionRow ν.conjugate) *
    kostkaCount ρ.conjugate (partitionRow τ)) (Nat.Partition.conjugate_conjugate ν).symm

/-- Nonzero coefficients require dominance in the indicated direction. -/
theorem blockTest_support (h : blockTest n ν lam ≠ 0) : partitionDominanceLE lam ν := by
  rw [blockTest_eq] at h
  obtain ⟨ρ,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hr
  have hd := partitionDominanceLE_conjugate (μ := ν.conjugate) (ν := ρ) (kostkaCount_dominance ha)
  rw [Nat.Partition.conjugate_conjugate] at hd
  exact partitionDominanceLE_trans (kostkaCount_dominance hb) hd

end LeanSF.QtKostka
