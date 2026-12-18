module

public import Papers.QtKostka.RowKernel
public import Papers.QtKostka.CochargeOdd

/-!
# Genuine infinite principal specialization

Define the coefficient of order r using the finite specialization
through the letter of exponent r. Prove independence of every larger
cutoff, and compare to the count with no bound on the entries.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalWords FundamentalPolynomials PowerSeries SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {A : Finset (Fin (n-1))} {r : ℕ}

/-- The Schur function at the infinite alphabet of consecutive powers.
The cutoff depends on the coefficient and is justified below. -/
noncomputable def principalSeries (lam : Nat.Partition n) : PowerSeries ℚ :=
  PowerSeries.mk fun d => coeff d (principalEval X d (schur (PowerSeries ℚ) lam))

/-- The exact expansion by standard tableaux, with unrestricted weak sequences. -/
theorem principalSeries_sum (lam : Nat.Partition n) :
    principalSeries lam = ∑ x : SYT lam, sequenceSeries n (tableauDes x) := by
  apply PowerSeries.ext
  intro d
  rw [principalSeries, coeff_mk, principalEval_cutSeries, map_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => (coeff_sequenceSeries n (tableauDes x) le_rfl).symm

/-- Finite specialization stabilizes at every coefficient after including all letters that fit. -/
theorem coeff_principalSeries (lam : Nat.Partition n) (hb : r ≤ b) :
    coeff r (principalSeries lam) =
      coeff r (principalEval X b (schur (PowerSeries ℚ) lam)) := by
  rw [principalSeries_sum, principalEval_cutSeries, map_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => coeff_sequenceSeries n (tableauDes x) hb

/-- The infinite principal specialization, with its denominator cleared. -/
theorem principalSeries_cocharge (lam : Nat.Partition n) :
    qProduct X n * principalSeries lam = ∑ x : SYT lam, X ^ cocharge x := by
  rw [mul_comm, principalSeries_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => sequenceSeries_mul n (tableauDes x)

/-- The two equalities of (94) in the ring of formal series. -/
theorem principalSeries_odd (lam μ : Nat.Partition n) :
    qProduct X n * principalSeries lam =
      ∑ d ∈ Finset.range (n.choose 2 + 1), X ^ d *
        ∑ D ∈ (descentDomain μ).powerset,
          (schurBasis (PowerSeries ℚ) n).repr (refinedFunction (PowerSeries ℚ) μ D d) lam ∧
    qProduct X n * principalSeries lam =
      ∑ w ∈ oddWords lam μ, X ^ fillingDegree μ w.val := by
  have h := (principalSeries_cocharge lam).trans (cochargeOdd n lam μ _ X)
  exact ⟨h.trans (oddWords_sum_refined X lam μ),h⟩

end LeanSF.QtKostka
