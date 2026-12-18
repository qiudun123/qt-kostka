module

public import Papers.QtKostka.OddFormula

/-!
# The tableau formula

The actual list construction labels every standard tableau.
The first exponent is nonnegative as an integer before it is used
as a natural power. The second is the sum over the assigned cells.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {μ ν : Nat.Partition n}

/-- Theorem 1.11 with both exponent assertions and the tableau sum of (14). -/
def TableauFormula : Prop :=
  ∀ (n : ℕ) (lam μ : Nat.Partition n),
    (∀ x : SYT lam,
      0 ≤ (cocharge x : ℤ) - (degreeShift μ (tableauD μ x) : ℤ) ∧
      0 ≤ (majorShift μ (tableauD μ x) : ℤ)) ∧
    modifiedKostka lam μ = ∑ x : SYT lam,
      q ^ (cocharge x - degreeShift μ (tableauD μ x)) * t ^ majorShift μ (tableauD μ x)

/-- Match the odd terms, keeping the shift bound provided by each matched filling. -/
theorem tableauFormula : TableauFormula := by
  intro n lam μ
  constructor
  · intro x
    exact ⟨sub_nonneg.mpr (Int.ofNat_le.mpr (tableau_shift_le μ x)),Int.natCast_nonneg _⟩
  · exact (oddFormula n lam μ).trans (oddWords_eq_tableaux q t lam μ)

/-- The two nonnegative enumerators coincide before interpreting the parameters in the field. -/
theorem oddPolynomial_tableau (lam μ : Nat.Partition n) :
    oddPolynomial lam μ = ∑ x : SYT lam,
      MvPolynomial.X 0 ^ (cocharge x - degreeShift μ (tableauD μ x)) *
        MvPolynomial.X 1 ^ majorShift μ (tableauD μ x) :=
  oddWords_eq_tableaux _ _ lam μ

end LeanSF.QtKostka
