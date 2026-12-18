module

public import Papers.QtKostka.StaircaseWords

/-!
# The rightmost failure of a suffix inequality

The offending letter is uniquely determined. The offending suffix
has one more high letter, and its second letter cannot be the low one.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k}

/-- The increment on including the initial letter of a segment. -/
theorem suffixCount_succ (w : Fin n → Fin k) (p : Fin n) (a : Fin k) :
    suffixCount w p.val a = suffixCount w (p.val+1) a + if w p = a then 1 else 0 := by
  simp only [suffixCount, Finset.card_filter]
  have he : (if w p = a then 1 else 0 : ℕ) =
      ∑ j : Fin n, if j = p then (if w j = a then 1 else 0) else 0 := by simp
  rw [he,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy j p with h | rfl | h
  · simp [show ¬ p.val ≤ j.val by omega,show ¬ p.val + 1 ≤ j.val by omega,h.ne]
  · simp
  · simp [show p.val ≤ j.val by omega,show p.val + 1 ≤ j.val by omega,h.ne']

/-- Failure at p and validity of every later suffix, for every adjacent pair. -/
def FinalFailure (p : Fin n) (i : Fin (k-1)) (w : Fin n → Fin k) : Prop :=
  suffixCount w p.val (left i) < suffixCount w p.val (right i) ∧
    ∀ q : ℕ, p.val < q → ∀ j : Fin (k-1), suffixCount w q (right j) ≤ suffixCount w q (left j)

/-- The first letter must be the high letter. -/
theorem FinalFailure.high (h : FinalFailure p i w) : w p = right i := by
  by_contra hn
  have ht := h.1
  have hg := h.2 (p.val+1) (by omega) i
  rw [suffixCount_succ,suffixCount_succ w p (right i),ite_eq_right hn] at ht
  omega

/-- The excess is exactly one. -/
theorem FinalFailure.balance (h : FinalFailure p i w) :
    suffixCount w p.val (right i) = suffixCount w p.val (left i) + 1 ∧
    suffixCount w (p.val+1) (right i) = suffixCount w (p.val+1) (left i) := by
  have ht := h.1
  have hg := h.2 (p.val+1) (by omega) i
  have hn : w p ≠ left i := h.high.trans_ne (left_lt_right i).ne'
  rw [suffixCount_succ w p (left i),suffixCount_succ w p (right i),
    ite_eq_right hn,ite_eq_left h.high] at ht ⊢
  omega

/-- The next letter, if present, cannot be the low letter. -/
theorem FinalFailure.next_ne (h : FinalFailure p i w) {u : Fin n} (hu : u.val = p.val + 1) :
    w u ≠ left i := by
  intro he
  have hn : w u ≠ right i := he.trans_ne (left_lt_right i).ne
  have ht := h.balance.2
  have hg := h.2 (u.val+1) (by omega) i
  rw [← hu,suffixCount_succ w u (left i),suffixCount_succ w u (right i),
    ite_eq_left he,ite_eq_right hn] at ht
  omega

end LeanSF.QtKostka
