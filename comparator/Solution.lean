module

public import QtKostka.Bridge

public section

namespace QtKostka.Challenge
open scoped Classical Matrix
open QtKostka.Bridge

/-- A positive power sum exists and is unique. -/
theorem powers_exist (r : ℕ+) : ∃! P, IsPower r P := by
  exact ⟨_,(power_iff r _).mpr rfl,fun P h => (power_iff r P).mp h⟩

/-- Both plethystic substitutions exist uniquely. -/
theorem substitutions_exist :
    (∃! A, Scales q A) ∧ (∃! B, Scales t B) := by
  exact ⟨⟨_,(scales_iff 0 _).mpr rfl,fun A h => (scales_iff 0 A).mp h⟩,
    ⟨_,(scales_iff 1 _).mpr rfl,fun B h => (scales_iff 1 B).mp h⟩⟩

/-- The defining conditions pick out exactly one stable symmetric function. -/
theorem modified_exists_unique {n : ℕ} (μ : Nat.Partition n) :
    ∃! F, IsModified μ F := by
  exact ⟨_,(modified_iff μ _).mpr rfl,fun F h => (modified_iff μ F).mp h⟩

/-- There is exactly one column of Schur coefficients, also in degree zero. -/
theorem column_exists_unique {n : ℕ} (μ : Nat.Partition n) :
    ∃! c, IsColumn μ c := by
  exact ⟨_,(column_iff μ _).mpr rfl,fun c h => (column_iff μ c).mp h⟩

/-- The HHL formula for all finite alphabets. -/
theorem hhl_identity {n : ℕ} (μ : Nat.Partition n) (F : Sym)
    (h : IsModified μ F) (m : ℕ) : letters m F = fillingPolynomial q t μ m := by
  rw [(modified_iff μ F).mp h, letters_eq]
  exact LeanSF.QtKostka.hhl μ m

/-- Theorem 1.1 in the original incidence convention. -/
theorem odd_formula {n : ℕ} (lam μ : Nat.Partition n) (c : Nat.Partition n → K)
    (h : IsColumn μ c) :
    c lam = ∑ w ∈ oddWords lam μ, q ^ inversion μ w.val * t ^ majorIndex μ w.val := by
  rw [(column_iff μ c).mp h, words_eq]
  exact LeanSF.QtKostka.oddFormula n lam μ

/-- Corollary 1.2 and the evaluation in the polynomial semiring. -/
theorem positivity {n : ℕ} (lam μ : Nat.Partition n) (c : Nat.Partition n → K)
    (h : IsColumn μ c) :
    (∃! p, includeNat p = c lam) ∧
    ∀ p, includeNat p = c lam → MvPolynomial.eval (fun _ => (1 : ℕ)) p = Fintype.card (SYT lam) := by
  rw [(column_iff μ c).mp h]
  exact ⟨LeanSF.QtKostka.kostkaPositivity n lam μ,LeanSF.QtKostka.modifiedKostka_at_one lam μ⟩

/-- The multiset deletion never requests a missing occurrence. -/
theorem deletion_exact {n : ℕ} (lam μ : Nat.Partition n) (d : ℕ) :
    deletionDemand μ d lam ≤ descentInput μ d lam := by
  with_unfolding_all exact LeanSF.QtKostka.deletionDemand_le μ d lam

/-- The lists have the same length and optional lookup never reaches its default. -/
theorem ranks_valid {n : ℕ} (lam μ : Nat.Partition n) (d : ℕ) :
    Fintype.card (TableauLevel lam d) = (orderedDescents μ d lam).length ∧
    ∀ x : TableauLevel lam d, rankAt x < (orderedDescents μ d lam).length := by
  rw [sorted_eq]
  exact ⟨LeanSF.QtKostka.tableauLevel_card μ d lam,
    fun x => (rank_eq μ x).trans_lt (Fin.isLt _)⟩

/-- Theorems 1.10 and 6.3, with the order and the padded odd image of the specific matching. -/
theorem tableau_bijection {n k : ℕ} (μ : Nat.Partition n) (α : Fin k → ℕ)
    (hα : IsWeakComposition n α) :
    ∃ e : TableauPairs n α ≃ ContentWords n α,
      (∀ p, descents μ (e p).val = assigned μ p.2.2 ∧
        fillingDegree μ (e p).val = cocharge p.2.2) ∧
      (∀ (lam : Nat.Partition n) (h : PaddedContent lam α) (p : TableauPairs n α),
        OddFilling (lam := lam) μ ((padWord h).symm (e p)) ↔ p.1 = lam) ∧
      (∀ p r, statistics μ p = statistics μ r → (PreferredPair p ↔ PreferredPair r) →
        (fillingKey μ (standardize (e p).val) < fillingKey μ (standardize (e r).val) ↔
          pairKey p < pairKey r)) := by
  obtain ⟨e,hstat,hodd,hord⟩ := LeanSF.QtKostka.tableauBijection n k μ α hα
  refine ⟨e,?_,?_,?_⟩
  · intro p
    rw [assigned_eq]
    exact hstat p
  · intro lam h p
    rw [odd_iff]
    exact hodd lam h p
  · intro p r h he
    rw [statistics, statistics, assigned_eq, assigned_eq] at h
    exact hord p r h he

/-- Theorem 1.11. Both exponent inequalities precede the use of natural powers. -/
theorem tableau_formula {n : ℕ} (lam μ : Nat.Partition n) (c : Nat.Partition n → K)
    (h : IsColumn μ c) :
    (∀ x : SYT lam,
      0 ≤ (cocharge x : ℤ) - (degreeShift μ (assigned μ x) : ℤ) ∧
      0 ≤ (majorShift μ (assigned μ x) : ℤ)) ∧
    c lam = ∑ x : SYT lam,
      q ^ (cocharge x - degreeShift μ (assigned μ x)) * t ^ majorShift μ (assigned μ x) := by
  rw [(column_iff μ c).mp h]
  simp only [assigned_eq]
  exact LeanSF.QtKostka.tableauFormula n lam μ

/-- Theorem 2.12 in every finite alphabet, with the multiplicity given by the exact odd fiber. -/
theorem refined_schur {n : ℕ} (μ : Nat.Partition n) (D : Finset (Fin n)) (d m : ℕ) :
    (refinedPolynomial ℤ μ D d m).IsSymmetric ∧
    refinedPolynomial K μ D d m =
      ∑ lam : Nat.Partition n, ((exactOdd lam μ d D).card : K) • s m lam := by
  refine ⟨((LeanSF.QtKostka.refinedSchur n μ D d).1 m).2,?_⟩
  simp only [exact_eq]
  exact refinement_eq μ D d m

/-- Check the two forced choices and rule out the alternative index two for 2010. -/
theorem printed_branch :
    ¬ Printed2010 ∧
    (exchangeInterval 2 (![1,0,2,0] : Fin 4 → ℕ)).filter
      (fun j => exchangeExponent 2 ![1,0,2,0] j 3 = 0) = {2} ∧
    (exchangeInterval 2 (![2,0,1,0] : Fin 4 → ℕ)).filter
      (fun j => exchangeExponent 2 ![2,0,1,0] j 3 = 0) = {1} := by
  exact ⟨LeanSF.QtKostka.printed2010_false.1,LeanSF.QtKostka.hook_forced_last⟩

end QtKostka.Challenge
