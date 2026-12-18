module

public import Papers.QtKostka.CutEquivalence
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Coefficientwise specialization of weak sequences

Nilpotence is used to read any prescribed finite range of coefficients.
The bounds below are uniform in the chosen quotient. Applying the result
at every order determines the whole generating function.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {R : Type*} [CommRing R] {z : R} {r : ℕ}

/-- None of the finite denominator products obstruct cancellation at a nilpotent argument. -/
theorem isUnit_qProduct (hz : IsNilpotent z) (m : ℕ) : IsUnit (qProduct z m) :=
  IsUnit.prod_iff.mpr fun i _ => (hz.pow_succ i).isUnit_one_sub

/-- Once higher powers vanish, all extra factors of the product are one. -/
theorem qProduct_stable (hz : z^(r+1) = 0) (hb : r ≤ b) (m : ℕ) :
    qProduct z (m+b) = qProduct z b := by
  induction m with
  | zero => rw [Nat.zero_add]
  | succ m ih =>
    rw [Nat.succ_add, qProduct_succ, pow_eq_zero_of_le (show r+1 ≤ m+b+1 by omega) hz,
      sub_zero, mul_one, ih]

/-- The weak sequence sum has denominator exactly the finite product in all orders.
This includes the zero-length sequence. -/
theorem blockSeries_stable (hz : z^(r+1) = 0) (hb : r ≤ b) (m : ℕ) :
    blockSeries z m b * qProduct z m = 1 := by
  have hc := isUnit_qProduct (show IsNilpotent z from ⟨_,hz⟩) b
  have he : blockSeries z m b * qProduct z m * qProduct z b = (1 : R) * qProduct z b := by
    rw [blockSeries_mul, qProduct_stable hz hb m, one_mul]
  exact hc.mul_right_cancel he

/-- the cut sequence expansion for (93) after clearing the unit denominator, through any requested order r. -/
theorem cutSeries_stable (hz : z^(r+1) = 0) (n : ℕ) (A : Finset (Fin (n-1)))
    (hb : r + A.card ≤ b) :
    cutSeries z n A b * qProduct z n = z ^ descentWeight (n := n) A := by
  rw [cutSeries_eq z n (show A.card ≤ b by omega), mul_assoc,
    blockSeries_stable hz (show r ≤ b - A.card by omega), mul_one]

/-- Larger bounds have exactly the same coefficients through the indicated order. -/
theorem cutSeries_congr (hz : z^(r+1) = 0) (n : ℕ) (A : Finset (Fin (n-1)))
    {c : ℕ} (hb : r ≤ b) (hc : r ≤ c) :
    cutSeries z n A b = cutSeries z n A c := by
  have he : ∀ (a : ℕ), r ≤ a → cutSeries z n A r = cutSeries z n A a := by
    intro a ha
    let g : CutSequence n (r+1) A → CutSequence n (a+1) A := fun v =>
      ⟨fun i => (v.val i).castLE (by omega), fun _ _ h => v.property.1 h,
        fun i hi => v.property.2 i hi⟩
    have hi : Function.Injective g := by
      intro v w h
      exact Subtype.ext (funext fun i => Fin.ext (congrArg (fun u : Fin (a+1) => u.val)
        (congrFun (congrArg Subtype.val h) i)))
    apply Fintype.sum_of_injective g hi
    · intro w hw
      apply pow_eq_zero_of_le _ hz
      by_contra! h
      have hu (i : Fin n) : (w.val i).val < r+1 :=
        lt_of_le_of_lt (Finset.single_le_sum (f := fun j => (w.val j).val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h
      apply hw
      exact ⟨⟨fun i => ⟨_,hu i⟩, fun _ _ hh => w.property.1 hh,
        fun i hii => w.property.2 i hii⟩,rfl⟩
    · intro v
      rfl
  exact (he b hb).symm.trans (he c hc)

end LeanSF.QtKostka
