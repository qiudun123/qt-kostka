module

public import Papers.QtKostka.MarkedPolynomial

/-!
# Cancellation inside one unsigned word

A sign change with the required shift by one in the chosen
parameter pairs the entire finite sum over signs. There is no
division. All other contributions, including the content, stay fixed.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField FundamentalWords FundamentalPolynomials
open SignedAlphabet FundamentalShuffle FundamentalSymmetricCompatibility
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {A : Type}

/-- Flip just the chosen sign, with the chosen position independent of the signs. -/
def flipSign (u : Fin n) (b : Fin n → Bool) (j : Fin n) : Bool :=
  if j = u then !(b j) else b j

/-- The flipped bit. -/
theorem flipSign_self (u : Fin n) (b : Fin n → Bool) : flipSign u b u = !(b u) :=
  ite_eq_left rfl

/-- No other bit changes. -/
theorem flipSign_ne {u j : Fin n} (b : Fin n → Bool) (hj : j ≠ u) :
    flipSign u b j = b j := ite_eq_right hj

/-- Sign change is an involution. -/
theorem flipSign_twice (u : Fin n) (b : Fin n → Bool) : flipSign u (flipSign u b) = b := by
  funext j
  by_cases hj : j = u
  · rw [hj, flipSign_self, flipSign_self, Bool.not_not]
  · rw [flipSign_ne _ hj, flipSign_ne _ hj]

variable [LinearOrder A] {μ : Nat.Partition n} {i : Fin 2} {e : Fin k × Bool ≃ A}
  {w : Fin n → Fin k} {u : Fin n}

/-- A unit increase of the selected exponent cancels the contribution of the positive sign. -/
theorem markedScalar_flip (b : Fin n → Bool) (hb : b u = false)
    (h : fillingWeight q t μ (markedRank e w (flipSign u b)) =
      parameter i * fillingWeight q t μ (markedRank e w b)) :
    markedScalar i e μ w b + markedScalar i e μ w (flipSign u b) = 0 := by
  have he : (∏ j ∈ Finset.univ.erase u, signFactor i (flipSign u b j)) =
      ∏ j ∈ Finset.univ.erase u, signFactor i (b j) :=
    Finset.prod_congr rfl fun j hj => congrArg (signFactor i) (flipSign_ne b (Finset.mem_erase.mp hj).1)
  rw [markedScalar, markedScalar, h,
    ← Finset.mul_prod_erase _ (fun j => signFactor i (b j)) (Finset.mem_univ u),
    ← Finset.mul_prod_erase _ (fun j => signFactor i (flipSign u b j)) (Finset.mem_univ u),
    he, flipSign_self, hb]
  simp only [signFactor, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  ring

/-- All sign choices for the word cancel in pairs. -/
theorem signingSum_cancel (u : Fin n)
    (h : ∀ b : Fin n → Bool, b u = false →
      fillingWeight q t μ (markedRank e w (flipSign u b)) =
        parameter i * fillingWeight q t μ (markedRank e w b)) :
    signingSum i e μ w = 0 := by
  apply Finset.sum_involution (fun b _ => flipSign u b)
  · intro b _
    by_cases hb : b u = false
    · exact markedScalar_flip b hb (h b hb)
    · have he : flipSign u b u = false := by
        rw [flipSign_self, Bool.eq_true_of_not_eq_false hb, Bool.not_true]
      have ht := markedScalar_flip _ he (h _ he)
      rw [flipSign_twice, add_comm] at ht
      exact ht
  · intro b _ _ he
    have hx := congrFun he u
    rw [flipSign_self] at hx
    cases hb : b u <;> simp [hb] at hx
  · exact fun _ _ => Finset.mem_univ _
  · exact fun b _ => flipSign_twice u b

end LeanSF.QtKostka
