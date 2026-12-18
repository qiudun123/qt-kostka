module

public import Papers.QtKostka.UpperPosition
public import Papers.QtKostka.HigherZeros

/-!
# From finite certificates to the original odd fillings

There are two independent checks. The invariant polynomial is zero
on higher flags and its output at the chosen word is one. Position
minimality then detects the word in the original odd filling algorithm.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {w : OutputWord lam}

/-- Test a proposed polynomial, its higher zero values and all exchange values. -/
theorem odd_of_certificate {s : ℕ} {B : Fin n → ℕ} {L : List (OrbitTerm n)}
    {r : List (Fin (n-1))} {A : List (ExchangeRow n)}
    (hp : EarlierLower μ w) (hs : (s : ℤ) = (n.choose 2 : ℤ) - fillingDegree μ w.val)
    (hB : ∀ j, boxLabel (reading μ j) = B j)
    (hg : Packet (partitionRow lam.conjugate) s L)
    (hz : HigherZeros μ (descents μ w.val) (partitionRow lam.conjugate) B L)
    (hr : sortingSteps lam = r)
    (hl : ListsRefinements w (A.map Prod.fst))
    (ha : ChecksRows B L r A) (hv : rowTotal A = 1) : OddFilling μ w := by
  apply odd_of_upper_value hp hs (hg.invariant μ) (hz.vanish hB (rows_total _) hg)
  rw [hr,← rowTotal_sound hB hl ha,hv,bitValue_one]
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact one_ne_zero

end LeanSF.QtKostka
