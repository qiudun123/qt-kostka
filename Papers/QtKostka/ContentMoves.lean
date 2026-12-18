module

public import Papers.QtKostka.TableauRepresentation

/-!
# The moving coefficient and tableau invariance

At a switch preserving the row conditions the moving coefficient is
nonzero, even when the switched tableau fails the column test. We can
therefore test invariance by equality of extended values.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {T : StandardWord n} {i : Fin (n-1)}
  {f : TableauSpace lam}

/-- A row-preserving switch out of a standard tableau never has ratio t. -/
theorem TableauStandard.moving_ne (h : TableauStandard lam T)
    (hr : TableauRows lam (adjacentWord i T)) :
    tableauValue lam T (largeLetter i) ≠ tau n * tableauValue lam T (smallLetter i) := by
  by_cases hc : TableauColumns lam (adjacentWord i T)
  · exact h.movable ⟨hr,hc⟩
  intro he
  have h₁ := contentPower_succ.mp
    (show contentPower lam (T.symm (largeLetter i)) =
      tau n * contentPower lam (T.symm (smallLetter i)) from he)
  have h₂ := contentPower_succ.mp
    (show contentPower lam (T.symm (smallLetter i)) =
      tau n * contentPower lam (T.symm (largeLetter i)) from h.2.ratio hc)
  omega

/-- Away from the zero of the moving coefficient a t-eigenvector has equal values. -/
theorem exchange_fixed_iff {K : Type*} [Field K] {t x y a b : K}
    (hxy : x ≠ y) (ht : y ≠ t * x) :
    exchange t x y a b = t * a ↔ b = a := by
  have hm : moveWeight t x y ≠ 0 := by
    rw [moveWeight_eq t hxy]
    exact div_ne_zero (sub_ne_zero.mpr ht) (sub_ne_zero.mpr hxy.symm)
  have he : exchange t x y a b - t * a = moveWeight t x y * (b-a) := by
    unfold exchange moveWeight
    ring
  rw [← sub_eq_zero, he, mul_eq_zero, or_iff_right hm, sub_eq_zero]

/-- Applying a fixed generator leaves the extended value unchanged across a permitted row move. -/
theorem tableau_fixed_move (hf : tableauOperator lam i f = tau n • f)
    (h : TableauStandard lam T) (hr : TableauRows lam (adjacentWord i T)) :
    extendTableau lam f (adjacentWord i T) = extendTableau lam f T := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have he := congrFun hf (⟨T,h⟩ : SYT lam)
  rw [tableauOperator_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [show extendTableau lam f T = f ⟨T,h⟩ from extendTableau_on f ⟨T,h⟩]
  exact (exchange_fixed_iff (h.adjacent_ne i) (h.moving_ne hr)).mp he

/-- The equality of the extended values holds on all adjacent row-increasing permutations. -/
theorem tableau_fixed_rows (hf : tableauOperator lam i f = tau n • f)
    (h : TableauRows lam T) (hr : TableauRows lam (adjacentWord i T)) :
    extendTableau lam f (adjacentWord i T) = extendTableau lam f T := by
  by_cases hc : TableauColumns lam T
  · exact tableau_fixed_move hf ⟨h,hc⟩ hr
  by_cases hd : TableauColumns lam (adjacentWord i T)
  · have he : adjacentWord i (adjacentWord i T) = T := switchLetters_twice _ _ _
    have hx := tableau_fixed_move hf (T := adjacentWord i T) ⟨hr,hd⟩ (he.symm ▸ h)
    rwa [he, eq_comm] at hx
  rw [extendTableau_off f (fun h' => hd h'.2), extendTableau_off f (fun h' => hc h'.2)]

end LeanSF.QtKostka
