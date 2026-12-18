module

public import Papers.QtKostka.NumberBoxes
public import Papers.QtKostka.ForcedRises

/-!
# A rectangle for each standard tableau

Subtracting the running count of descents gives an unrestricted
weakly increasing sequence of smaller height. The inverse adds the
steps back, and the total shift is the descent weight.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalWords FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {A : Finset (Fin (n-1))}

/-- Reading the bounded entries as natural numbers preserves every comparison. -/
theorem sequence_isOrdinary (v : CutSequence n (b+1) A) :
    IsOrdinary A (fun i => (v.val i).val) :=
  ⟨fun _ _ h => v.property.1 h, fun i hi => v.property.2 i hi⟩

/-- Subtract the forced increments. -/
noncomputable def removeSteps (v : CutSequence n (b+1) A) :
    BlockSequence n (b - A.card) :=
  ⟨fun i => ⟨(v.val i).val - cutLevel A i,
    Nat.lt_succ_of_le (subtractCuts_le (sequence_isOrdinary v)
      (fun j => Nat.le_of_lt_succ (v.val j).isLt) i)⟩,
    fun _ _ h => subtractCuts_mono (sequence_isOrdinary v) h⟩

/-- Add the prescribed rises back to a sequence in the smaller rectangle. -/
noncomputable def restoreSteps (h : A.card ≤ b) (u : BlockSequence n (b - A.card)) :
    CutSequence n (b+1) A := by
  let w : Fin n → Fin (b+1) := fun i => ⟨(u.val i).val + cutLevel A i, by
    have hu := (u.val i).isLt
    have he : cutLevel A i ≤ A.card :=
      Finset.card_le_card fun a ha => ((mem_prefixCuts A i a).mp ha).1
    omega⟩
  refine ⟨w, (isOrdinary_iff_adjacent A w).mpr ?_⟩
  intro i
  have hu : (u.val (left i)).val ≤ (u.val (right i)).val := u.property (left_lt_right i).le
  simp only [Fin.le_def, Fin.lt_def, w, cutLevel_step]
  by_cases hi : i ∈ A <;> simp only [hi, ite_true, ite_false, true_implies, false_implies, and_true] <;> omega

/-- The forced-rise sequences are in bijection with the original unrestricted blocks. -/
noncomputable def cutEquiv (n : ℕ) {A : Finset (Fin (n-1))} (h : A.card ≤ b) :
    CutSequence n (b+1) A ≃ BlockSequence n (b - A.card) where
  toFun := removeSteps
  invFun := restoreSteps h
  left_inv v := Subtype.ext (funext fun i =>
    Fin.ext (Nat.sub_add_cancel (cutLevel_le (sequence_isOrdinary v) i)))
  right_inv u := Subtype.ext (funext fun i => Fin.ext (Nat.add_sub_cancel (u.val i).val (cutLevel A i)))

/-- Total weight before and after removing the mandatory rises. -/
theorem cutEquiv_weight (h : A.card ≤ b) (v : CutSequence n (b+1) A) :
    (∑ i, (v.val i).val) = descentWeight (n := n) A + blockWeight (cutEquiv n h v) := by
  rw [← sum_cutLevel, blockWeight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (Nat.add_sub_of_le (cutLevel_le (sequence_isOrdinary v) i)).symm

/-- Finite-alphabet valid version of the left side of the cut sequence expansion for (93). -/
noncomputable def cutSeries {R : Type*} [CommRing R] (z : R) (n : ℕ)
    (A : Finset (Fin (n-1))) (b : ℕ) : R :=
  ∑ v : CutSequence n (b+1) A, z ^ (∑ i, (v.val i).val)

/-- A forced monomial times the sum over the independent weak part. -/
theorem cutSeries_eq {R : Type*} [CommRing R] (z : R) (n : ℕ)
    {A : Finset (Fin (n-1))} (h : A.card ≤ b) :
    cutSeries z n A b = z ^ descentWeight (n := n) A * blockSeries z n (b - A.card) := by
  rw [cutSeries, blockSeries, Finset.mul_sum]
  apply Fintype.sum_equiv (cutEquiv n h)
  intro v
  rw [cutEquiv_weight h v, pow_add]

end LeanSF.QtKostka
