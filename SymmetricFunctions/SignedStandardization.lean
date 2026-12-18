module

public import SymmetricFunctions.FiniteKeyRank
public import SymmetricFunctions.SignedAlphabet

/-! Signed word standardization: equal negative letters follow row order and equal positive letters reverse it. -/

@[expose] public section

namespace LeanSF.SignedStandardization

open SignedAlphabet

variable {n : ℕ} {α : Type*} [LinearOrder α]

noncomputable def key (rowRank : Equiv.Perm (Fin n)) (w : Fin n → Letter α)
    (i : Fin n) : Letter α ×ₗ Fin n := by
  classical
  exact toLex (w i, if IsNegative (w i) then rowRank i else Fin.rev (rowRank i))

omit [LinearOrder α] in
theorem key_injective (rowRank : Equiv.Perm (Fin n)) (w : Fin n → Letter α) :
    Function.Injective (key rowRank w) := by
  classical
  intro i j h
  have hw : w i = w j := congrArg (fun x => (ofLex x).1) h
  have ht := congrArg (fun x => (ofLex x).2) h
  change (if IsNegative (w i) then rowRank i else Fin.rev (rowRank i)) =
    (if IsNegative (w j) then rowRank j else Fin.rev (rowRank j)) at ht
  rw [← hw] at ht
  split_ifs at ht
  · exact rowRank.injective ht
  · exact rowRank.injective (Fin.rev_injective ht)

theorem key_lt_iff (rowRank : Equiv.Perm (Fin n)) (w : Fin n → Letter α) (i j : Fin n) :
    key rowRank w i < key rowRank w j ↔ w i < w j ∨ w i = w j ∧
      (IsNegative (w i) ∧ rowRank i < rowRank j ∨
        ¬ IsNegative (w i) ∧ rowRank j < rowRank i) := by
  classical
  simp only [key, Prod.Lex.toLex_lt_toLex]
  by_cases hw : w i = w j
  · rw [hw]
    by_cases hn : IsNegative (w j) <;> simp [hn, Fin.rev_lt_rev]
  · simp [hw]

noncomputable def standardize (rowRank : Equiv.Perm (Fin n)) (w : Fin n → Letter α) :
    Equiv.Perm (Fin n) :=
  FiniteKeyRank.rank (key rowRank w) (key_injective rowRank w)

theorem standardize_lt_iff (rowRank : Equiv.Perm (Fin n)) (w : Fin n → Letter α)
    (i j : Fin n) :
    standardize rowRank w i < standardize rowRank w j ↔ w i < w j ∨ w i = w j ∧
      (IsNegative (w i) ∧ rowRank i < rowRank j ∨
        ¬ IsNegative (w i) ∧ rowRank j < rowRank i) := by
  rw [standardize, FiniteKeyRank.rank_lt_iff, key_lt_iff]

theorem precedes_iff_standardize_lt (rowRank : Equiv.Perm (Fin n)) (w : Fin n → Letter α)
    {i j : Fin n} (hij : rowRank i < rowRank j) :
    Precedes (w i) (w j) ↔ standardize rowRank w i < standardize rowRank w j := by
  rw [precedes_iff_signed_order, standardize_lt_iff]
  simp only [hij, not_lt_of_ge hij.le, and_true, and_false, or_false]

theorem positive_lt_iff_standardize_lt (rowRank : Equiv.Perm (Fin n)) (w : Fin n → α)
    {i j : Fin n} (hij : rowRank i < rowRank j) :
    w i < w j ↔ standardize rowRank (positive ∘ w) i <
      standardize rowRank (positive ∘ w) j := by
  exact (precedes_positive_positive (w i) (w j)).symm.trans
    (precedes_iff_standardize_lt rowRank (positive ∘ w) hij)

theorem standardize_eq_iff (rowRank : Equiv.Perm (Fin n)) (w : Fin n → Letter α)
    (σ : Equiv.Perm (Fin n)) :
    standardize rowRank w = σ ↔ StrictMono (key rowRank w ∘ σ.symm) := by
  exact FiniteKeyRank.rank_eq_iff _ _ σ

theorem standardize_positive_perm (rowRank σ : Equiv.Perm (Fin n)) :
    standardize rowRank (positive ∘ σ) = σ := by
  rw [standardize_eq_iff]
  intro i j hij
  rw [Function.comp_apply, Function.comp_apply, key_lt_iff]
  apply Or.inl
  simp only [Function.comp_apply, Equiv.apply_symm_apply, positive, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hij

theorem key_lt_iff_le_and_tie (rowRank : Equiv.Perm (Fin n)) (w : Fin n → Letter α)
    {i j : Fin n} (hij : i ≠ j) :
    key rowRank w i < key rowRank w j ↔ w i ≤ w j ∧
      (w i = w j → (IsNegative (w i) ↔ rowRank i < rowRank j)) := by
  rw [key_lt_iff]
  have hr : rowRank i ≠ rowRank j := fun h => hij (rowRank.injective h)
  by_cases hw : w i = w j
  · rw [hw]
    rcases lt_or_gt_of_ne hr with hr | hr <;> simp [hr, not_lt_of_ge hr.le]
  · simp [hw, le_iff_lt_or_eq]

end LeanSF.SignedStandardization
