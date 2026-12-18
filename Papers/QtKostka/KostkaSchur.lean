module

public import Papers.QtKostka.KostkaBranch

/-!
# Complete products in the ordinary Schur basis

Iterate the proved horizontal Pieri rule in the prescribed order of
the alphabet. The coefficient recursion is exactly the branching of
the actual sets of semistandard tableaux.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {m k : ℕ} {μ : Nat.Partition m} {α : Fin k → ℕ}

/-- Expansion of the empty product. -/
theorem complete_prod_empty (R : Type*) [CommRing R] (α : Fin 0 → ℕ)
    (hα : IsWeakComposition n α) :
    (∏ i, complete R (α i)) =
      ∑ lam : Nat.Partition n, (kostkaCount lam α : R) • schur R lam := by
  have hn : 0 = n := by simpa [IsWeakComposition] using hα
  rw [← hn] at hα ⊢
  rw [Fintype.sum_subsingleton _ (Nat.Partition.indiscrete 0), schur_zero,
    kostkaCount_empty _ hα, Nat.cast_one, one_smul, Fintype.prod_empty]

/-- A horizontal-strip indicator is the summand in the fixed-content branching sum. -/
theorem kostkaCount_smul_branch (R : Type*) [CommRing R] (lam : Nat.Partition n)
    {β : Fin (k+1) → ℕ} (hβ : IsWeakComposition n β)
    (hm : m + β (Fin.last k) = n) :
    ∑ μ : Nat.Partition m, (kostkaCount μ (initialContent β) : R) •
      (if HorizontalStrip μ lam then schur R lam else 0) =
        (kostkaCount lam β : R) • schur R lam := by
  rw [kostkaCount_branch lam hβ hm, Nat.cast_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro μ _
  split_ifs <;> simp

/-- Schur expansion of a product of complete functions of prescribed degrees. -/
theorem complete_prod_schur (R : Type*) [CommRing R] [Algebra ℚ R]
    (hα : IsWeakComposition n α) :
    (∏ i, complete R (α i)) =
      ∑ lam : Nat.Partition n, (kostkaCount lam α : R) • schur R lam := by
  induction k generalizing n with
  | zero => exact complete_prod_empty R α hα
  | succ k ih =>
    let m := ∑ i, initialContent α i
    have hm : m + α (Fin.last k) = n := initialContent_total hα
    rw [Fin.prod_univ_castSucc]
    change (∏ i, complete R (initialContent α i)) * complete R (α (Fin.last k)) = _
    rw [ih (initialContent_weak hα hm), Finset.sum_mul]
    simp only [smul_mul_assoc, schur_mul_complete R _ hm, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun lam _ => kostkaCount_smul_branch R lam hα hm

end LeanSF.QtKostka
