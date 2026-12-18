module

public import Papers.QtKostka.QChoice

/-!
# The q order and its effect on comparisons

Compare by absolute value, placing a positive letter just before its
negative partner. Ties of negative letters go in reverse reading order.
Thus the inversion test on equal values depends only on the earlier sign.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField SignedAlphabet
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ ρ : Nat.Partition n} {k : ℕ} {w : Fin n → Fin k} {u v x : Fin n}

/-- Absolute values first and positive before negative at each value. -/
def qAlphabet (k : ℕ) : Fin k × Bool ≃ (Fin k ×ₗ Bool) := toLex

/-- The ranks used with the first parameter. -/
noncomputable def qRank (w : Fin n → Fin k) (b : Fin n → Bool) :=
  markedRank (qAlphabet k) w b

/-- Forward comparison under the first order, including the equal-value case. -/
theorem qRank_lt (w : Fin n → Fin k) (b : Fin n → Bool) (h : u < v) :
    qRank w b v < qRank w b u ↔ w v < w u ∨ w v = w u ∧ b u = true := by
  rw [qRank, markedRank, signedRank_lt _ h, Precedes, isNegative_mark]
  change toLex (w v,b v) < toLex (w u,b u) ∨ toLex (w v,b v) = toLex (w u,b u) ∧ b v = true ↔ _
  cases hu : b u <;> cases hv : b v <;>
    simp [Prod.Lex.toLex_lt_toLex]

/-- Flipping the selected sign does not change any descent. -/
theorem IsQChoice.descents_eq (h : IsQChoice μ w u v) (b : Fin n → Bool) :
    descents μ (qRank w (flipSign u b)) = descents μ (qRank w b) := by
  ext j
  rw [descents, descents, Finset.mem_filter, Finset.mem_filter]
  apply and_congr_right
  intro hj
  rw [qRank_lt _ _ (lt_lower hj), qRank_lt _ _ (lt_lower hj)]
  by_cases he : j = u
  · subst j
    simp only [(h.2.2.2 hj).symm, false_and, or_false]
  · rw [flipSign_ne _ he]

/-- The only new inversion pair is the chosen one. -/
theorem IsQChoice.inversions_eq (h : IsQChoice μ w u v) (b : Fin n → Bool) (hb : b u = false) :
    inversionPairs μ (qRank w (flipSign u b)) = insert (u,v) (inversionPairs μ (qRank w b)) := by
  ext ⟨i,j⟩
  rw [mem_inversionPairs, Finset.mem_insert, mem_inversionPairs, Prod.mk.injEq]
  by_cases ha : Attacks μ i j
  · have hj := ((attacks_iff _ _ _).mp ha).1
    rw [qRank_lt _ _ hj, qRank_lt _ _ hj]
    by_cases hi : i = u
    · subst i
      have he : w j = w u ↔ j = v :=
        ⟨fun he => h.2.2.1 _ ha he.symm, fun he => he.symm ▸ h.2.1.symm⟩
      simp only [ha, true_and, flipSign_self, hb, Bool.not_false, he, and_true,
        Bool.false_eq_true, and_false, or_false]
      exact or_comm
    · simp only [hi, false_and, false_or, flipSign_ne b hi]
  · have hn : ¬ (i = u ∧ j = v) := by
      rintro ⟨rfl,rfl⟩
      exact ha h.1
    simp only [ha, hn, false_and, false_or]

end LeanSF.QtKostka
