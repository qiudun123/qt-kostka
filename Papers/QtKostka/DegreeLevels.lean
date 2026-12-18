module

public import Papers.QtKostka.WordMoments

/-!
# Equality of the cumulative bounds after summing degrees

We add the first moment to the sum of the cumulative counts before
cancelling in the natural numbers. This avoids relying on truncated
subtraction. The first and last levels are included in every sum.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- The degree cutoff on admissible vectors. -/
noncomputable def lowAdmissible (n : ℕ) (d : ℤ) (α : Fin k → ℕ) :
    Finset (Admissible n α) :=
  Finset.univ.filter fun e => (admissibleWeight e : ℤ) ≤ d

/-- The ordinary inversion count cannot exceed the number of pairs. -/
theorem ordinaryInversions_le {A : Type*} [LinearOrder A] (w : Fin n → A) :
    ordinaryInversions w ≤ n.choose 2 := by
  rw [← card_positionPairs]
  exact Finset.card_filter_le _ _

/-- Every weight in the admissible family is at most the staircase. -/
theorem admissibleWeight_le (hα : IsWeakComposition n α) (e : Admissible n α) :
    admissibleWeight e ≤ n.choose 2 := by
  obtain ⟨w, rfl⟩ := contentCode_surjective hα e
  rw [contentCode_weight]
  exact ordinaryInversions_le _

/-- Number of cutoffs in the closed interval [0,N] that admit one weight. -/
theorem cutoff_count (N a : ℕ) :
    (∑ d ∈ Finset.range (N+1), if (a : ℤ) ≤ (d : ℤ) then 1 else 0) = N + 1 - a := by
  have he : (Finset.range (N+1)).filter (fun (d : ℕ) => (a : ℤ) ≤ (d : ℤ)) =
      Finset.Ico a (N+1) := by
    ext d
    simp [and_comm]
  rw [← Finset.card_filter, he, Nat.card_Ico]

/-- Double-count pairs of an element and an allowed degree bound. -/
theorem sum_cutoff_card {A : Type*} [Fintype A] (N : ℕ) (w : A → ℕ) :
    (∑ d ∈ Finset.range (N+1),
      (Finset.univ.filter fun a => (w a : ℤ) ≤ (d : ℤ)).card) =
      ∑ a, (N + 1 - w a) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => cutoff_count _ _

/-- The cumulative counts plus the first moment give the size of the product set. -/
theorem cutoff_card_add_weight {A : Type*} [Fintype A] (N : ℕ) (w : A → ℕ)
    (hw : ∀ a, w a ≤ N) :
    (∑ d ∈ Finset.range (N+1),
      (Finset.univ.filter fun a => (w a : ℤ) ≤ (d : ℤ)).card) +
      ∑ a, w a = (N + 1) * Fintype.card A := by
  rw [sum_cutoff_card, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _a : A, (N + 1) := Finset.sum_congr rfl fun a _ =>
      Nat.sub_add_cancel ((hw a).trans (Nat.le_succ _))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- The two outer cumulative bounds in (53) have equal sums over all levels. -/
theorem sum_lowAdmissible_eq (μ : Nat.Partition n) (hα : IsWeakComposition n α) :
    (∑ d ∈ Finset.range (n.choose 2 + 1), (lowAdmissible n d α).card) =
      ∑ d ∈ Finset.range (n.choose 2 + 1), (lowContent μ d α).card := by
  have he := cutoff_card_add_weight (n.choose 2) admissibleWeight (admissibleWeight_le hα)
  have hw := cutoff_card_add_weight (n.choose 2)
    (fun v : ContentWords n α => fillingDegree μ v.val) (fun v => fillingDegree_le μ v.val)
  rw [card_admissible_eq_words hα] at he
  rw [sum_degree_eq_weights μ hα] at hw
  exact Nat.add_right_cancel (he.trans hw.symm)

/-- Once independence gives the remaining inequality, equality is forced at every degree. -/
theorem lowAdmissible_card_of_le (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (h : ∀ d : ℕ, d ≤ n.choose 2 → (lowAdmissible n d α).card ≤ (lowContent μ d α).card)
    (d : ℕ) (hd : d ≤ n.choose 2) :
    (lowAdmissible n d α).card = (lowContent μ d α).card := by
  by_contra hne
  have he := (h d hd).lt_of_ne hne
  exact (Finset.sum_lt_sum (s := Finset.range (n.choose 2 + 1))
    (f := fun (j : ℕ) => (lowAdmissible n j α).card) (g := fun (j : ℕ) => (lowContent μ j α).card)
    (fun j hj => h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    ⟨d, Finset.mem_range.mpr (Nat.lt_succ_of_le hd), he⟩).ne (sum_lowAdmissible_eq μ hα)

end LeanSF.QtKostka
