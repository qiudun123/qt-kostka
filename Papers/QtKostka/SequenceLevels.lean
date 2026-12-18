module

public import Papers.QtKostka.IndependentSteps
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Coefficients of the unrestricted sequence sum

Each sequence of total r has every entry at most r.
The unbounded level is therefore finite, and its size is the
coefficient at r of every sufficiently large finite sum.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalWords FundamentalPolynomials PowerSeries
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {A : Finset (Fin (n-1))} {r : ℕ}

/-- Sequences in the cut sequence expansion at exponent r, without any bounds on the entries. -/
abbrev SequenceLevel (n : ℕ) (A : Finset (Fin (n-1))) (r : ℕ) :=
  {v : Fin n → ℕ // IsOrdinary A v ∧ (∑ i, v i) = r}

/-- The bounded level used for comparison. -/
noncomputable def cutLevelSet (n : ℕ) (A : Finset (Fin (n-1))) (b r : ℕ) :
    Finset (CutSequence n (b+1) A) :=
  Finset.univ.filter fun v => (∑ i, (v.val i).val) = r

/-- Restriction of the codomain does not omit any word at this weight. -/
noncomputable def boundedLevel (n : ℕ) (A : Finset (Fin (n-1))) (hb : r ≤ b) :
    SequenceLevel n A r ≃ ↥(cutLevelSet n A b r) where
  toFun v := by
    have hi (i : Fin n) : v.val i < b+1 := Nat.lt_succ_of_le
      ((Finset.single_le_sum (f := v.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (v.property.2.le.trans hb))
    let w : CutSequence n (b+1) A :=
      ⟨fun i => ⟨_,hi i⟩, fun _ _ h => v.property.1.1 h, fun j hj => v.property.1.2 j hj⟩
    exact ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v.property.2⟩⟩
  invFun w := ⟨fun i => (w.val.val i).val, sequence_isOrdinary w.val,
    (Finset.mem_filter.mp w.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finiteness of every coefficient is proved separately from its numerical formula. -/
theorem sequenceLevel_finite (n : ℕ) (A : Finset (Fin (n-1))) (r : ℕ) :
    Finite (SequenceLevel n A r) :=
  Finite.of_injective _ (boundedLevel n A (le_refl r)).injective

/-- The unbounded generating function with its actual counting coefficients. -/
noncomputable def sequenceSeries (n : ℕ) (A : Finset (Fin (n-1))) : PowerSeries ℚ :=
  PowerSeries.mk fun r => (Nat.card (SequenceLevel n A r) : ℚ)

/-- Agreement of coefficients starting at the exact height r. -/
theorem coeff_sequenceSeries (n : ℕ) (A : Finset (Fin (n-1))) (hb : r ≤ b) :
    coeff r (sequenceSeries n A) = coeff r (cutSeries X n A b : PowerSeries ℚ) := by
  rw [sequenceSeries, coeff_mk, Nat.card_congr (boundedLevel n A hb),
    Nat.card_eq_fintype_card, Fintype.card_coe, cutSeries]
  simp only [map_sum, coeff_X_pow, eq_comm (a := r), ← Finset.sum_filter,
    Finset.sum_const, nsmul_one, cutLevelSet]

end LeanSF.QtKostka
