module

import Solution

/-! Examples that consume only the public results. Each signature is checked by Lean. -/

open LeanSF.QtKostka LeanSF.CoefficientField
open scoped Classical

-- A polynomial with no negative coefficients for an arbitrary pair of partitions.
example {n : ℕ} (lam μ : Nat.Partition n) :
    ∃ p, naturalParameterEmbedding p = modifiedKostka lam μ :=
  (kostkaPositivity n lam μ).exists

-- Evaluating the natural polynomial never requires a rational-function evaluation map.
example {n : ℕ} (lam μ : Nat.Partition n) :
    MvPolynomial.eval (fun _ => (1 : ℕ)) (oddPolynomial lam μ) = Fintype.card (SYT lam) :=
  modifiedKostka_at_one lam μ _ (oddPolynomial_spec lam μ)

-- The cardinality of the descent list depends on the shape and the level.
example {n : ℕ} (lam μ ν : Nat.Partition n) (d : ℕ) :
    (orderedDescents μ d lam).length = (orderedDescents ν d lam).length :=
  (tableauLevel_card μ d lam).symm.trans (tableauLevel_card ν d lam)

-- The initial exponent remains nonnegative when formed in the integers.
example {n : ℕ} (lam μ : Nat.Partition n) (x : SYT lam) :
    0 ≤ (cocharge x : ℤ) - (degreeShift μ (tableauD μ x) : ℤ) :=
  ((tableauFormula n lam μ).1 x).1

-- Read the two-variable polynomial rule using just the public specification.
example {n : ℕ} (μ : Nat.Partition n) :
    ∃ c, QtKostka.Challenge.IsColumn μ c ∧ ∀ lam, ∃! p, QtKostka.Challenge.includeNat p = c lam := by
  obtain ⟨c,h,_⟩ := QtKostka.Challenge.column_exists_unique μ
  exact ⟨c,h,fun lam => (QtKostka.Challenge.positivity lam μ c h).1⟩
