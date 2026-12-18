module

public import Papers.QtKostka.TableauWeights

/-!
# Collecting terms by degree and descent set

Organize any sum over fillings by the two original statistics.
Only degrees in the interval from the shift through the number
of pairs are used, as on the right side of (19).
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ}

variable {R M B : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- The pair of exponents attached to each filling contributes this weight. -/
noncomputable def fillingWeight (q t : R) (μ : Nat.Partition n) (w : Fin n → Fin k) : R :=
  q ^ inversion μ w * t ^ majorIndex μ w

/-- The constant weight on a degree and descent fiber. -/
noncomputable def levelWeight (q t : R) (μ : Nat.Partition n)
    (D : Finset (Fin n)) (d : ℕ) : R :=
  q ^ (d - degreeShift μ D) * t ^ majorShift μ D

/-- The two weights agree on the whole fiber. -/
theorem fillingWeight_eq (q t : R) (μ : Nat.Partition n) (w : Fin n → Fin k) :
    fillingWeight q t μ w = levelWeight q t μ (descents μ w) (fillingDegree μ w) := by
  rw [fillingWeight, levelWeight, (degree_budget μ w).1, (degree_budget μ w).2]

/-- Group the sum over any set of words, keeping the exact bounds of (19). -/
theorem sum_fillingWeight (q t : R) (μ : Nat.Partition n) (s : Finset B)
    (w : B → Fin n → Fin k) (f : B → M) :
    (∑ x ∈ s, fillingWeight q t μ (w x) • f x) =
      ∑ D ∈ (descentDomain μ).powerset, ∑ d ∈ Finset.Icc (degreeShift μ D) (n.choose 2),
        levelWeight q t μ D d •
          ∑ x ∈ (s.filter fun y => descents μ (w y) = D ∧ fillingDegree μ (w y) = d), f x := by
  have hD : ∀ x ∈ s, descents μ (w x) ∈ (descentDomain μ).powerset :=
    fun x _ => Finset.mem_powerset.mpr (descents_subset μ (w x)).1
  rw [← Finset.sum_fiberwise_of_maps_to hD]
  apply Finset.sum_congr rfl
  intro D _
  have hd : ∀ x ∈ s.filter (fun y => descents μ (w y) = D),
      fillingDegree μ (w x) ∈ Finset.Icc (degreeShift μ D) (n.choose 2) := by
    intro x hx
    rw [← (Finset.mem_filter.mp hx).2]
    exact Finset.mem_Icc.mpr ⟨degreeShift_le μ _,fillingDegree_le μ _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hd]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.filter_filter, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hx).2
  rw [fillingWeight_eq, h1, h2]

end LeanSF.QtKostka
