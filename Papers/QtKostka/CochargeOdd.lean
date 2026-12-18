module

public import Papers.QtKostka.PartitionLex

/-!
# Cocharge and the degree of odd words

The degree histogram and the cocharge histogram have the same
transform under the ordinary Kostka matrix. Triangular cancellation
determines each shape, even in degrees above the range of the words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ}

/-- The two finite sets have equal sizes in each degree. -/
theorem cochargeLevel_card (lam μ : Nat.Partition n) (d : ℕ) :
    (cochargeLevel lam d).card = (oddLevel lam μ d).card := by
  apply kostka_sum_injective (f := fun ν => (cochargeLevel ν d).card)
    (g := fun ν => (oddLevel ν μ d).card)
  intro ν
  exact (degree_card_cocharge μ (rows_total ν) d).symm.trans (degree_card_odd μ (rows_total ν) d)

/-- The cocharge is bounded by the same degree budget, with the zero case included. -/
theorem cocharge_le (x : SYT lam) : cocharge x ≤ n.choose 2 := by
  have hx : 0 < (cochargeLevel lam (cocharge x)).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [cochargeLevel_card lam lam] at hx
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hx
  exact (Finset.mem_filter.mp hw).2 ▸ fillingDegree_le lam w.val

/-- The odd sum with the degree first, still using the original incidence condition. -/
theorem oddWords_sum {R : Type*} [CommRing R] (z : R) (lam μ : Nat.Partition n) :
    (∑ w ∈ oddWords lam μ, z ^ fillingDegree μ w.val) =
      ∑ d ∈ Finset.range (n.choose 2 + 1), (oddLevel lam μ d).card • z ^ d := by
  have h : ∀ w ∈ oddWords lam μ, fillingDegree μ w.val ∈ Finset.range (n.choose 2 + 1) :=
    fun w _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (fillingDegree_le μ w.val))
  rw [← Finset.sum_fiberwise_of_maps_to' h (fun j => z ^ j)]
  simp only [Finset.sum_const, oddLevel]

/-- Lemma 6.1 as an identity with arbitrary coefficient ring and indeterminate. -/
def CochargeOdd : Prop :=
  ∀ (n : ℕ) (lam μ : Nat.Partition n) (R : Type*) [CommRing R] (z : R),
    (∑ x : SYT lam, z ^ cocharge x) = ∑ w ∈ oddWords lam μ, z ^ fillingDegree μ w.val

/-- Equality in Equation (92), including the polynomial indeterminate as a special case. -/
theorem cochargeOdd : CochargeOdd := by
  intro n lam μ R _ z
  rw [oddWords_sum, sum_powers_by_level z cocharge (n.choose 2) cocharge_le]
  exact Finset.sum_congr rfl fun d _ => congrArg (fun m : ℕ => m • z ^ d)
    (cochargeLevel_card lam μ d)

/-- Cleared principal specialization, valid through any chosen order of the variable. -/
theorem principalEval_odd {R : Type*} [CommRing R] {z : R} {r : ℕ}
    (hz : z^(r+1) = 0) (lam μ : Nat.Partition n) (hb : r + n ≤ b) :
    principalEval z b (schur R lam) * qProduct z n =
      ∑ w ∈ oddWords lam μ, z ^ fillingDegree μ w.val :=
  (principalEval_cocharge hz lam hb).trans (cochargeOdd n lam μ R z)

/-- The middle expression in (94) using the actual stable coordinates. -/
theorem oddWords_sum_refined {R : Type*} [CommRing R] (z : R) (lam μ : Nat.Partition n) :
    (∑ w ∈ oddWords lam μ, z ^ fillingDegree μ w.val) =
      ∑ d ∈ Finset.range (n.choose 2 + 1), z ^ d *
        ∑ D ∈ (descentDomain μ).powerset,
          (schurBasis R n).repr (refinedFunction R μ D d) lam := by
  rw [oddWords_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hd : (oddLevel lam μ d).card = ∑ D ∈ (descentDomain μ).powerset,
      (exactOdd lam μ d D).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun w : OutputWord lam => descents μ w.val)
      (t := (descentDomain μ).powerset) (fun w _ => Finset.mem_powerset.mpr
        (descents_subset μ w.val).1)]
    exact Finset.sum_congr rfl fun D _ => oddLevel_filter_card lam μ d D
  rw [hd, nsmul_eq_mul, Nat.cast_sum, mul_comm]
  simp only [refinedFunction_repr_odd]

end LeanSF.QtKostka
