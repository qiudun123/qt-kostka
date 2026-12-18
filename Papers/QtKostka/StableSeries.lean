module

public import Papers.QtKostka.CauchySeries

/-!
# The full homogeneous comparison before (94)

Realize the equality in the degree n submodule over formal series.
All descent sets and degrees appearing on the right are those of
the refined symmetric functions.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalWords FundamentalPolynomials PowerSeries SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {A : Finset (Fin (n-1))} {r : ℕ}

/-- Equality of the entire stable symmetric functions immediately preceding (94). -/
theorem principalSeries_refined (μ : Nat.Partition n) :
    qProduct (X : PowerSeries ℚ) n • (∑ lam : Nat.Partition n, principalSeries lam • schurBasis (PowerSeries ℚ) n lam) =
      ∑ d ∈ Finset.range (n.choose 2 + 1), (X : PowerSeries ℚ) ^ d •
        ∑ D ∈ (descentDomain μ).powerset, refinedFunction (PowerSeries ℚ) μ D d := by
  apply (schurBasis (PowerSeries ℚ) n).repr.injective
  apply Finsupp.ext
  intro lam
  simpa [map_sum, map_smul, Finsupp.finsetSum_apply, Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul] using (principalSeries_odd lam μ).1

end LeanSF.QtKostka
