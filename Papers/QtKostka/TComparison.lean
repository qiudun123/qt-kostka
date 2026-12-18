module

public import Papers.QtKostka.TChoice

/-!
# The t order and its comparisons

Place all positive letters before the negative ones and reverse the
order of the absolute values on the latter. An earlier position has
a strictly larger unsigned value, while equality is still allowed for
a later neighbor.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField SignedAlphabet
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ ρ : Nat.Partition n} {k : ℕ} {w : Fin n → Fin k} {u v x : Fin n}

/-- Sign first, and reversed absolute values among the negative letters. -/
def tAlphabet (k : ℕ) : Fin k × Bool ≃ (Bool ×ₗ Fin k) where
  toFun a := toLex (a.2, if a.2 then a.1.rev else a.1)
  invFun x := (if (ofLex x).1 then (ofLex x).2.rev else (ofLex x).2, (ofLex x).1)
  left_inv := by
    rintro ⟨a,b⟩
    cases b <;> simp
  right_inv := by
    intro x
    obtain ⟨⟨b,a⟩,rfl⟩ := toLex.surjective x
    cases b <;> simp

/-- Standardization in the second signed order. -/
noncomputable def tRank (w : Fin n → Fin k) (b : Fin n → Bool) :=
  markedRank (tAlphabet k) w b

/-- A large later neighbor contributes exactly for a negative selected sign. -/
theorem tRank_after (b : Fin n → Bool) (h : u < v) (hw : w u ≤ w v) :
    tRank w b v < tRank w b u ↔ b u = true := by
  rw [tRank, markedRank, signedRank_lt _ h, Precedes, isNegative_mark]
  change tAlphabet k (w v,b v) < tAlphabet k (w u,b u) ∨
    tAlphabet k (w v,b v) = tAlphabet k (w u,b u) ∧ b v = true ↔ _
  rcases hw.lt_or_eq with hlt | he
  · cases hu : b u <;> cases hv : b v <;>
      simp [tAlphabet, Prod.Lex.toLex_lt_toLex, Fin.rev_lt_rev, hlt, hlt.not_gt, hlt.ne']
  · rw [he]
    cases hu : b u <;> cases hv : b v <;> simp [tAlphabet, Prod.Lex.toLex_lt_toLex]

/-- An earlier neighbor contributes exactly for a positive selected sign. -/
theorem IsTChoice.before (h : IsTChoice μ w u) (b : Fin n → Bool) (hv : v < u) :
    tRank w b u < tRank w b v ↔ b u = false := by
  have hl := h.2.1 v hv
  rw [tRank, markedRank, signedRank_lt _ hv, Precedes, isNegative_mark]
  change tAlphabet k (w u,b u) < tAlphabet k (w v,b v) ∨
    tAlphabet k (w u,b u) = tAlphabet k (w v,b v) ∧ b u = true ↔ _
  cases hu : b u <;> cases hh : b v <;>
    simp [tAlphabet, Prod.Lex.toLex_lt_toLex, Fin.rev_lt_rev, hl, hl.not_gt, hl.ne]

/-- Any forward comparison not meeting the position is unchanged. -/
theorem tRank_unaffected (b : Fin n → Bool) (hx : x ≠ u) (hv : v ≠ u) (h : x < v) :
    tRank w (flipSign u b) v < tRank w (flipSign u b) x ↔ tRank w b v < tRank w b x := by
  rw [tRank, markedRank, tRank, markedRank, signedRank_lt _ h, signedRank_lt _ h,
    flipSign_ne b hx, flipSign_ne b hv]

end LeanSF.QtKostka
