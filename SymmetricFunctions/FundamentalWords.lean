module

public import SymmetricFunctions.FiniteWordAdjacency
public import SymmetricFunctions.SignedStandardization
public import Mathlib.Data.Finset.Filter

/-! Ordinary and signed fundamental-word fibers of canonical standardization. -/

@[expose] public section

namespace LeanSF.FundamentalWords

open FiniteWordAdjacency SignedAlphabet

variable {n : ℕ} {α : Type*} [LinearOrder α]

def IsOrdinary (S : Finset (Fin (n - 1))) (w : Fin n → α) : Prop :=
  Monotone w ∧ ∀ i ∈ S, w (left i) < w (right i)

def IsSigned (S : Finset (Fin (n - 1))) (w : Fin n → Letter α) : Prop :=
  Monotone w ∧ ∀ i, w (left i) = w (right i) → (IsNegative (w (left i)) ↔ i ∈ S)

noncomputable def ascents (rowRank σ : Equiv.Perm (Fin n)) : Finset (Fin (n - 1)) := by
  classical
  exact Finset.univ.filter (fun i => rowRank (σ.symm (left i)) < rowRank (σ.symm (right i)))

@[simp] theorem mem_ascents (rowRank σ : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :
    i ∈ ascents rowRank σ ↔ rowRank (σ.symm (left i)) < rowRank (σ.symm (right i)) := by
  classical
  simp only [ascents, Finset.mem_filter, Finset.mem_univ, true_and]

theorem isOrdinary_iff_adjacent (S : Finset (Fin (n - 1))) (w : Fin n → α) :
    IsOrdinary S w ↔ ∀ i, w (left i) ≤ w (right i) ∧ (i ∈ S → w (left i) < w (right i)) := by
  rw [IsOrdinary, monotone_iff_adjacent]
  exact forall_and.symm

theorem isSigned_iff_adjacent (S : Finset (Fin (n - 1))) (w : Fin n → Letter α) :
    IsSigned S w ↔ ∀ i, w (left i) ≤ w (right i) ∧
      (w (left i) = w (right i) → (IsNegative (w (left i)) ↔ i ∈ S)) := by
  rw [IsSigned, monotone_iff_adjacent]
  exact forall_and.symm

theorem standardize_eq_iff_isSigned (rowRank σ : Equiv.Perm (Fin n))
    (w : Fin n → Letter α) :
    SignedStandardization.standardize rowRank w = σ ↔
      IsSigned (ascents rowRank σ) (w ∘ σ.symm) := by
  rw [SignedStandardization.standardize_eq_iff, strictMono_iff_adjacent, isSigned_iff_adjacent]
  apply forall_congr'
  intro i
  have hne : σ.symm (left i) ≠ σ.symm (right i) :=
    fun h => (ne_of_lt (left_lt_right i)) (σ.symm.injective h)
  simpa only [Function.comp_apply, mem_ascents] using
    SignedStandardization.key_lt_iff_le_and_tie rowRank w hne

theorem positive_isSigned_iff (S : Finset (Fin (n - 1))) (w : Fin n → α) :
    IsSigned S (positive ∘ w) ↔ IsOrdinary S w := by
  classical
  rw [isSigned_iff_adjacent, isOrdinary_iff_adjacent]
  apply forall_congr'
  intro i
  simp only [Function.comp_apply, positive, IsNegative, Prod.Lex.toLex_le_toLex,
    toLex_inj, Prod.mk.injEq, and_true]
  by_cases hi : i ∈ S <;> by_cases he : w (left i) = w (right i) <;>
    simp [hi, he, le_iff_lt_or_eq]

theorem standardize_positive_eq_iff_isOrdinary (rowRank σ : Equiv.Perm (Fin n))
    (w : Fin n → α) :
    SignedStandardization.standardize rowRank (positive ∘ w) = σ ↔
      IsOrdinary (ascents rowRank σ) (w ∘ σ.symm) := by
  rw [standardize_eq_iff_isSigned]
  exact positive_isSigned_iff _ _

end LeanSF.FundamentalWords
