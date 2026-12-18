module

public import Papers.QtKostka.QComparison
public import Papers.QtKostka.SurvivingSupport

/-!
# The first scaled Schur condition

An equal attack gives a sign change raising the inversion statistic by
exactly one, with no change in the major index. Every surviving word
has distinct entries within a row, hence the required dominance bound.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField SignedAlphabet
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ ρ : Nat.Partition n} {k : ℕ} {w : Fin n → Fin k} {u v x : Fin n}

/-- The arm-corrected statistic increases by one. -/
theorem IsQChoice.inversion_succ (h : IsQChoice μ w u v) (b : Fin n → Bool) (hb : b u = false) :
    inversion μ (qRank w (flipSign u b)) = inversion μ (qRank w b) + 1 := by
  have hn : (u,v) ∉ inversionPairs μ (qRank w b) := by
    intro hx
    have hh := (mem_inversionPairs.mp hx).2
    have ht := (qRank_lt w b ((attacks_iff _ _ _).mp h.1).1).mp hh
    exact ht.elim (fun hl => hl.ne h.2.1.symm) (fun hp => Bool.false_ne_true (hb.symm.trans hp.2))
  have he : inversionCount μ (qRank w (flipSign u b)) = inversionCount μ (qRank w b) + 1 := by
    rw [inversionCount, h.inversions_eq b hb, Finset.card_insert_of_notMem hn, inversionCount]
  rw [← inversion_add_arm, ← inversion_add_arm, h.descents_eq] at he
  omega

/-- The shift of the weight is exactly the first parameter. -/
theorem IsQChoice.weight (h : IsQChoice μ w u v) (b : Fin n → Bool) (hb : b u = false) :
    fillingWeight q t μ (qRank w (flipSign u b)) = q * fillingWeight q t μ (qRank w b) := by
  rw [fillingWeight, fillingWeight, h.inversion_succ b hb, majorIndex, majorIndex,
    h.descents_eq, pow_succ]
  ring

/-- Every row of an unsigned word surviving the q test has distinct values. -/
theorem q_distinct (hs : signingSum 0 (qAlphabet k) μ w ≠ 0)
    (u v : Fin n) (hr : rowAt μ u = rowAt μ v) (hw : w u = w v) : u = v := by
  by_contra he
  have hc : ∃ i j, Attacks μ i j ∧ w i = w j := by
    rcases lt_or_gt_of_ne he with hl | hl
    · exact ⟨u,v,.inl ((index_lt_iff μ _ _).mp hl |>.resolve_left hr.not_gt),hw⟩
    · exact ⟨v,u,.inl ((index_lt_iff μ _ _).mp hl |>.resolve_left hr.not_lt),hw.symm⟩
  obtain ⟨a,_,ha⟩ := exists_qChoice hc
  exact hs (signingSum_cancel a ha.weight)

/-- The q flag with respect to the original diagram. -/
theorem filling_q_flag (μ : Nat.Partition n) :
    ∀ ν, (schurBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit 0) n
        (fillingFunction q t μ)) ν ≠ 0 → partitionDominanceLE μ ν := by
  let _ : Fintype (Fin n ×ₗ Bool) := SignedAlphabet.fintype (Fin n)
  apply filling_flag 0 (qAlphabet n)
  intro ρ w hw hs
  exact row_distinct_dominance hw (q_distinct hs)

end LeanSF.QtKostka
