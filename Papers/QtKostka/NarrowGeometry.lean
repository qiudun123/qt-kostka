module

public import Papers.QtKostka.FinalFailure
public import Papers.QtKostka.Rectangle

/-!
# Geometry for width at most two

In rectangle numbering every attacking pair has distance one.
The possible intermediate box for a vertical pair is attacked
from the top exactly when it attacks the bottom.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k} {a b c : Fin n}

/-- The open interval description in rectangle coordinates. -/
theorem attack_interval :
    Attacks μ a b ↔ rectangleNumber μ a < rectangleNumber μ b ∧
      rectangleNumber μ b < rectangleNumber μ a + width μ := by
  rw [attacks_iff, (rectangleNumber_strict μ).lt_iff_lt,rectangleNumber_lt_next_iff]

/-- Unit distance is forced even when the diagram omits boxes of the rectangle. -/
theorem attack_step (hm : width μ ≤ 2) (h : Attacks μ a b) :
    rectangleNumber μ b = rectangleNumber μ a + 1 := by
  obtain ⟨h₁,h₂⟩ := attack_interval.mp h
  omega

/-- Uniqueness at the outgoing end of an attack. -/
theorem attack_target_unique (hm : width μ ≤ 2) (h : Attacks μ a b) (g : Attacks μ a c) :
    b = c :=
  (rectangleNumber_strict μ).injective ((attack_step hm h).trans (attack_step hm g).symm)

/-- Uniqueness at the incoming end of an attack. -/
theorem attack_source_unique (hm : width μ ≤ 2) (h : Attacks μ a c) (g : Attacks μ b c) :
    a = b :=
  (rectangleNumber_strict μ).injective
    (Nat.add_right_cancel ((attack_step hm h).symm.trans (attack_step hm g)))

/-- Both descriptions of the open rectangle interval between two boxes of a column. -/
theorem attack_lower_iff (ha : a ∈ descentDomain μ) :
    Attacks μ a b ↔ Attacks μ b (lower μ a) := by
  rw [attack_interval,attack_interval,rectangleNumber_lower ha]
  omega

/-- A pair at rectangle distance at most two crossing the cut can reach only two positions. -/
theorem narrow_crossing (ha : a < p) (hb : p ≤ b)
    (hab : rectangleNumber μ b ≤ rectangleNumber μ a + 2) :
    b = p ∨ b.val = p.val + 1 := by
  have hp := rectangleNumber_strict μ ha
  by_contra! h
  have hj : p.val + 1 < b.val := by omega
  let j : Fin n := ⟨p.val+1,hj.trans b.isLt⟩
  have h₁ := rectangleNumber_strict μ (show p < j from Nat.lt_succ_self _)
  have h₂ := rectangleNumber_strict μ (show j < b from hj)
  omega

/-- Neither possible endpoint can hold the low letter. -/
theorem FinalFailure.crossing_ne (h : FinalFailure p i w) (ha : a < p) (hb : p ≤ b)
    (hab : rectangleNumber μ b ≤ rectangleNumber μ a + 2) : w b ≠ left i := by
  rcases narrow_crossing ha hb hab with he | he
  · rw [he,h.high]
    exact (left_lt_right _).ne'
  · exact h.next_ne he

end LeanSF.QtKostka
