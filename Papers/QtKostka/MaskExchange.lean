module

public import Papers.QtKostka.OrbitTerms

/-!
# Certifying one opposite generator over the color field

Cross multiplication reduces one exchange to six shifts and five
binary additions. The denominator is nonzero by injectivity of the
coordinates of the original diagram.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- The residual of the exchange with coordinates X^x and X^y and proposed value c. -/
def exchangeMask (x y a b c : ℕ) : ℕ :=
  (a <<< (y+1)) ^^^ (a <<< y) ^^^ (b <<< y) ^^^ (b <<< (x+1)) ^^^
    (c <<< y) ^^^ (c <<< x)

/-- A zero residual validates the exchange when the two coordinates differ. -/
theorem exchangeMask_sound (x y a b c : ℕ) (h : bitValue n (exchangeMask x y a b c) = 0)
    (hx : tau n ^ x ≠ tau n ^ y) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    exchange (tau n) (tau n ^ x) (tau n ^ y) (bitValue n a) (bitValue n b) = bitValue n c := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  dsimp only
  rw [exchange_eq _ hx,div_eq_iff (sub_ne_zero.mpr hx.symm),← sub_eq_zero]
  simp only [exchangeMask,bitValue_xor,bitValue_shift,pow_succ] at h
  simp only [sub_eq_add_neg,CharTwo.neg_eq]
  convert h using 1
  ring

/-- One step, located by the positions of the two adjacent letters. -/
theorem fillingOperator_mask {B : Fin n → ℕ} (hB : ∀ j, boxLabel (reading μ j) = B j)
    (i : Fin (n-1)) (T : StandardWord n) (f : StandardWord n → ColorField n)
    {l r : Fin n} {a b c : ℕ} (hl : T l = smallLetter i) (hr : T r = largeLetter i)
    (ha : f T = bitValue n a) (hb : f (adjacentWord i T) = bitValue n b)
    (hc : bitValue n (exchangeMask (B r) (B l) a b c) = 0) :
    fillingOperator μ true i f T = bitValue n c := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have hx := (coordinates_injective μ T).ne (smallLetter_lt i).ne'
  have he := opposite_exchange_apply μ i f T
  dsimp only at he
  rw [he,ha]
  rw [coordinates_apply,coordinates_apply,← hr,← hl,T.symm_apply_apply,T.symm_apply_apply,
    hB,hB] at hx
  have hl' : T.symm (smallLetter i) = l := T.symm_apply_eq.mpr hl.symm
  have hr' : T.symm (largeLetter i) = r := T.symm_apply_eq.mpr hr.symm
  rw [coordinates_apply,coordinates_apply,hl',hr',hB,hB]
  change exchange _ _ _ _ (f (adjacentWord i T)) = _
  rw [hb]
  exact exchangeMask_sound _ _ _ _ _ hc hx

end LeanSF.QtKostka
