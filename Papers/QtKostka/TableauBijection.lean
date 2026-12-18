module

public import Papers.QtKostka.TableauMatch

/-!
# Bijection between pairs of tableaux and fillings

Theorems 1.10 and 6.3 have a common proof. Besides the two statistics
we record the preferred shape and ordering properties of the particular
bijection constructed in the proof.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ}

/-- At any padded shape the exact image consists of the odd words. -/
theorem tableauMatch_odd (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (h : PaddedContent lam α) (p : TableauPairs n α) :
    OddFilling (lam := lam) μ ((padWord h).symm (tableauMatch μ hα p)) ↔ p.1 = lam :=
  (preferredWord_iff h μ _).symm.trans
    ((tableauMatch_preferred μ hα p).trans (preferredPair_iff h p))

/-- The full map (12) and both identities (13), with the additional order
and odd-image properties of the constructed bijection. -/
def TableauBijection : Prop :=
  ∀ (n k : ℕ) (μ : Nat.Partition n) (α : Fin k → ℕ), IsWeakComposition n α →
    ∃ e : TableauPairs n α ≃ ContentWords n α,
      (∀ p, descents μ (e p).val = tableauD μ p.2.2 ∧
        fillingDegree μ (e p).val = cocharge p.2.2) ∧
      (∀ (lam : Nat.Partition n) (h : PaddedContent lam α) (p : TableauPairs n α),
        OddFilling (lam := lam) μ ((padWord h).symm (e p)) ↔ p.1 = lam) ∧
      (∀ p q, pairStat μ p = pairStat μ q → (PreferredPair p ↔ PreferredPair q) →
        (fillingKey μ (standardize (e p).val) < fillingKey μ (standardize (e q).val) ↔
          pairKey p < pairKey q))

/-- Theorem 1.10, restated as Theorem 6.3. -/
theorem tableauBijection : TableauBijection := by
  intro n k μ α hα
  refine ⟨tableauMatch μ hα,?_,fun _ h => tableauMatch_odd μ hα h,tableauMatch_lt μ hα⟩
  intro p
  exact (Prod.mk.inj (tableauMatch_stat μ hα p)).symm

end LeanSF.QtKostka
