module

public import SymmetricFunctions.GeometricAlphabet
public import SymmetricFunctions.JacobiTrudi

/-! Actual geometric complete values clear to finite falling products, including every negative complete index. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def geometricCompleteDenominator (R : Type*) [CommRing R] (q : R) (r : ℕ) : R :=
  ∏ s ∈ Finset.range r, (1 - q ^ (s + 1))

theorem geometricCompleteDenominator_ne_zero (R : Type*) [CommRing R] [IsDomain R] (q : R)
    (hq : ∀ j : ℕ+, 1 - q ^ (j : ℕ) ≠ 0) (r : ℕ) :
    geometricCompleteDenominator R q r ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun s _ => hq ⟨s + 1, Nat.succ_pos s⟩)

theorem geometricCompleteDenominator_tail (R : Type*) [CommRing R] (q : R) (r d : ℕ) (hd : d ≤ r) :
    geometricCompleteDenominator R q r = geometricCompleteDenominator R q (r - d) *
      ∏ s ∈ Finset.range d, (1 - q ^ (r - s)) := by
  have h := Finset.prod_range_add (fun s => 1 - q ^ (s + 1)) (r - d) d
  rw [Nat.sub_add_cancel hd] at h
  change geometricCompleteDenominator R q r = _ at h
  rw [h]
  congr 1
  rw [← Finset.prod_range_reflect (fun s => 1 - q ^ (r - d + s + 1)) d]
  apply Finset.prod_congr rfl
  intro s hs
  have hs' : s < d := Finset.mem_range.mp hs
  congr 2
  omega

theorem geometricAlphabet_completeInt_cleared (R : Type*) [Field R] [Algebra ℚ R]
    (q : R) (hq0 : q ≠ 0) (hq : ∀ j : ℕ+, 1 - q ^ (j : ℕ) ≠ 0) (r d : ℕ) :
    geometricCompleteDenominator R q r * geometricAlphabet R q (completeInt R ((r : ℤ) - d)) =
      ∏ s ∈ Finset.range d, (1 - q ^ r * (q ^ s)⁻¹) := by
  by_cases hd : d ≤ r
  · rw [← Int.ofNat_sub hd, completeInt_natCast, geometricAlphabet_complete R q hq]
    change geometricCompleteDenominator R q r * (geometricCompleteDenominator R q (r - d))⁻¹ = _
    rw [geometricCompleteDenominator_tail R q r d hd, mul_right_comm,
      mul_inv_cancel₀ (geometricCompleteDenominator_ne_zero R q hq (r - d)), one_mul]
    apply Finset.prod_congr rfl
    intro s hs
    rw [pow_sub₀ q hq0 (by have hs' := Finset.mem_range.mp hs; omega)]
  · rw [completeInt_of_neg R (by omega), map_zero, mul_zero]
    symm
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : r < d))
    rw [mul_inv_cancel₀ (pow_ne_zero r hq0), sub_self]

end LeanSF.SymmetricFunction
