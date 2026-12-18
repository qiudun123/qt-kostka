module

public import Papers.QtKostka.Admissible
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weakly increasing sequences with a common upper bound

For positive length and bound, either the final digit is strictly below
the bound or we remove a final maximal digit. The resulting bijection
controls both the ordinary binomial and the weighted recursion.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {a b : ℕ}

/-- One block of length a with digits in the closed interval from zero to b. -/
abbrev BlockSequence (a b : ℕ) := {v : Fin a → Fin (b + 1) // Monotone v}

/-- The sum of the digits in a block. -/
def blockWeight (v : BlockSequence a b) : ℕ := ∑ i, (v.val i).val

/-- Increasing the permitted bound keeps all digits. -/
def raiseBound (v : BlockSequence a b) : BlockSequence a (b + 1) :=
  ⟨fun i => (v.val i).castSucc,
    fun _ _ h => Fin.castSucc_le_castSucc_iff.mpr (v.property h)⟩

/-- Appending the maximal value preserves weak increase. -/
def appendMaximum (v : BlockSequence a b) : BlockSequence (a + 1) b := by
  refine ⟨Fin.snoc (α := fun _ => Fin (b + 1)) v.val (Fin.last b), ?_⟩
  intro i j hij
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    exact Fin.le_last _
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact ((Fin.castSucc_lt_last j).not_ge hij).elim
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact v.property (Fin.castSucc_le_castSucc_iff.mp hij)

/-- The last digit of a raised sequence is not maximal. -/
theorem raised_ne_append (v : BlockSequence (a + 1) b) (u : BlockSequence a (b + 1)) :
    raiseBound v ≠ appendMaximum u := by
  intro h
  have he := congrFun (congrArg Subtype.val h) (Fin.last a)
  simp only [raiseBound, appendMaximum, Fin.snoc_last] at he
  exact (Fin.castSucc_lt_last _).ne he

/-- The two inclusions of the smaller rectangles jointly give a bijection. -/
theorem blockSplit_bijective (a b : ℕ) :
    Function.Bijective (Sum.elim raiseBound appendMaximum :
      BlockSequence (a + 1) b ⊕ BlockSequence a (b + 1) → BlockSequence (a + 1) (b + 1)) := by
  constructor
  · rintro (v | v) (u | u) h
    · apply congrArg Sum.inl
      exact Subtype.ext (funext fun i => Fin.castSucc_injective _
        (congrFun (congrArg Subtype.val h) i))
    · exact (raised_ne_append v u h).elim
    · exact (raised_ne_append u v h.symm).elim
    · apply congrArg Sum.inr
      apply Subtype.ext
      funext i
      have he := congrFun (congrArg Subtype.val h) i.castSucc
      simpa only [Sum.elim_inr, appendMaximum, Fin.snoc_castSucc] using he
  · intro v
    rcases (Fin.le_last (v.val (Fin.last a))).eq_or_lt with he | hl
    · let u : BlockSequence a (b+1) := ⟨fun i => v.val i.castSucc,
        fun _ _ h => v.property (Fin.castSucc_le_castSucc_iff.mpr h)⟩
      refine ⟨Sum.inr u, Subtype.ext ?_⟩
      funext i
      induction i using Fin.lastCases with
      | last => simpa only [Sum.elim_inr, appendMaximum, Fin.snoc_last] using he.symm
      | cast i => simp only [Sum.elim_inr, appendMaximum, Fin.snoc_castSucc, u]
    · have h (i : Fin (a+1)) : (v.val i).val < b + 1 :=
        (v.property (Fin.le_last i)).trans_lt hl
      exact ⟨Sum.inl ⟨fun i => ⟨(v.val i).val, h i⟩, fun _ _ hi => v.property hi⟩,
        Subtype.ext (funext fun _ => Fin.ext rfl)⟩

/-- The explicit decomposition by the last digit. -/
noncomputable def blockSplit (a b : ℕ) :
    BlockSequence (a+1) b ⊕ BlockSequence a (b+1) ≃ BlockSequence (a+1) (b+1) :=
  Equiv.ofBijective _ (blockSplit_bijective a b)

/-- The weight in the first case stays the same. -/
theorem blockWeight_raiseBound (v : BlockSequence a b) :
    blockWeight (raiseBound v) = blockWeight v := rfl

/-- The appended digit contributes its exact value. -/
theorem blockWeight_appendMaximum (v : BlockSequence a b) :
    blockWeight (appendMaximum v) = blockWeight v + b := by
  rw [blockWeight, Fin.sum_univ_castSucc]
  simp only [appendMaximum, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last, blockWeight]

/-- The all-zero sequence, defined also for zero length. -/
def zeroSequence (a b : ℕ) : BlockSequence a b :=
  ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- Its sum is zero. -/
theorem blockWeight_zero (a b : ℕ) : blockWeight (zeroSequence a b) = 0 := by
  simp [blockWeight, zeroSequence]

/-- If the length or the upper bound vanishes, all digits vanish. -/
@[instance_reducible] def uniqueSequence (h : a = 0 ∨ b = 0) : Unique (BlockSequence a b) where
  default := zeroSequence a b
  uniq v := by
    apply Subtype.ext
    funext i
    rcases h with rfl | rfl
    · exact Fin.elim0 i
    · apply Fin.ext
      change (v.val i).val = 0
      omega

/-- The unweighted size of a block is the ordinary binomial coefficient. -/
theorem card_blockSequence (a b : ℕ) :
    Fintype.card (BlockSequence a b) = (a+b).choose a := by
  induction a generalizing b with
  | zero =>
    let _ := uniqueSequence (a := 0) (b := b) (.inl rfl)
    rw [Fintype.card_unique, Nat.choose_zero_right]
  | succ a h =>
    induction b with
    | zero =>
      let _ := uniqueSequence (a := a+1) (b := 0) (.inr rfl)
      rw [Fintype.card_unique, Nat.add_zero, Nat.choose_self]
    | succ b ih =>
      rw [← Fintype.card_congr (blockSplit a b), Fintype.card_sum, ih, h,
        Nat.add_succ (a+1) b, Nat.choose_succ_succ, show a + (b+1) = a+1+b by omega, add_comm]

end LeanSF.QtKostka
