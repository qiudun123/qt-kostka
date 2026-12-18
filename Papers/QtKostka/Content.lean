module

public import Papers.QtKostka.PermutationSum
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Words of prescribed content and refinements

A vector on the full alphabet is used, so there is no deletion of zero parts.
Intervals are half-open in zero-based notation. A refinement must actually
restrict to a bijection from occurrences onto each prescribed interval.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ}

/-- A weak composition may have internal and trailing zero parts. -/
def IsWeakComposition (n : ℕ) (α : Fin k → ℕ) : Prop := ∑ a, α a = n

/-- The content condition counts every letter in the fixed alphabet. -/
def HasContent (α : Fin k → ℕ) (w : Fin n → Fin k) : Prop :=
  ∀ a, (Finset.univ.filter fun i => w i = a).card = α a

/-- The set of fillings of prescribed content, represented by reading words. -/
abbrev ContentWords (n : ℕ) (α : Fin k → ℕ) := {w : Fin n → Fin k // HasContent α w}

/-- The number of positions whose letters belong to any prescribed subset. -/
theorem count_letters {α : Fin k → ℕ} {w : Fin n → Fin k} (hw : HasContent α w)
    (s : Finset (Fin k)) :
    (Finset.univ.filter fun i => w i ∈ s).card = ∑ a ∈ s, α a := by
  unfold HasContent at hw
  simp only [← hw, Finset.card_filter]
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_ite_eq s (w i) (fun _ => 1)).symm

/-- Having the prescribed content forces the total size. -/
theorem HasContent.total {α : Fin k → ℕ} {w : Fin n → Fin k} (hw : HasContent α w) :
    IsWeakComposition n α := by
  rw [IsWeakComposition, ← count_letters hw Finset.univ]
  simp

/-- The number of labels before the block of a letter. -/
def blockStart (α : Fin k → ℕ) (a : Fin k) : ℕ := ∑ b ∈ Finset.Iio a, α b

/-- The number of labels up to and including the given block. -/
def blockEnd (α : Fin k → ℕ) (a : Fin k) : ℕ := ∑ b ∈ Finset.Iic a, α b

/-- The two partial sums differ by the specified multiplicity. -/
theorem blockEnd_eq (α : Fin k → ℕ) (a : Fin k) :
    blockEnd α a = blockStart α a + α a := by
  have e : Finset.Iic a = insert a (Finset.Iio a) := by
    ext b
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
    exact le_iff_eq_or_lt
  rw [blockEnd, blockStart, e, Finset.sum_insert (by simp), add_comm]

/-- Equation (15) as a half-open interval inside the standard alphabet. -/
def labelBlock (n : ℕ) (α : Fin k → ℕ) (a : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun j => blockStart α a ≤ j.val ∧ j.val < blockEnd α a

/-- The label block contains exactly the specified integers. -/
theorem mem_labelBlock {α : Fin k → ℕ} {a : Fin k} {j : Fin n} :
    j ∈ labelBlock n α a ↔ blockStart α a ≤ j.val ∧ j.val < blockEnd α a := by
  simp only [labelBlock, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Distinct blocks are ordered by their letters, regardless of empty intervening blocks. -/
theorem labelBlock_lt {α : Fin k → ℕ} {a b : Fin k} {u v : Fin n}
    (h : a < b) (hu : u ∈ labelBlock n α a) (hv : v ∈ labelBlock n α b) : u < v := by
  have hs : blockEnd α a ≤ blockStart α b := Finset.sum_le_sum_of_subset
    (fun _ hx => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hx).trans_lt h))
  exact (mem_labelBlock.mp hu).2.trans_le (hs.trans (mem_labelBlock.mp hv).1)

/-- Even when the content has zeros, a label cannot belong to two different blocks. -/
theorem labelBlock_unique {α : Fin k → ℕ} {a b : Fin k} {u : Fin n}
    (ha : u ∈ labelBlock n α a) (hb : u ∈ labelBlock n α b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (lt_irrefl u (labelBlock_lt h ha hb)).elim
  · exact h
  · exact (lt_irrefl u (labelBlock_lt h hb ha)).elim

/-- A refinement replaces the occurrences of each letter bijectively by its label block. -/
def IsRefinement (α : Fin k → ℕ) (w : Fin n → Fin k) (T : StandardWord n) : Prop :=
  ∀ a, Set.BijOn T {i | w i = a} ↑(labelBlock n α a)

/-- For a permutation it suffices to test membership at every position. -/
theorem refinement_iff_mem {α : Fin k → ℕ} {w : Fin n → Fin k} {T : StandardWord n} :
    IsRefinement α w T ↔ ∀ i, T i ∈ labelBlock n α (w i) := by
  constructor
  · exact fun h i => (h (w i)).mapsTo (show i ∈ {j | w j = w i} from rfl)
  · intro h a
    refine ⟨?_, T.injective.injOn, ?_⟩
    · intro i hi
      change w i = a at hi
      rw [← hi]
      exact h i
    · intro j hj
      refine ⟨T.symm j, ?_, T.apply_symm_apply j⟩
      have he := h (T.symm j)
      rw [T.apply_symm_apply] at he
      exact labelBlock_unique he hj

/-- A refinement respects the strict order between different letters. -/
theorem IsRefinement.lt {α : Fin k → ℕ} {w : Fin n → Fin k} {T : StandardWord n}
    (h : IsRefinement α w T) {i j : Fin n} (hij : w i < w j) : T i < T j :=
  labelBlock_lt hij (refinement_iff_mem.mp h i) (refinement_iff_mem.mp h j)

/-- The rank of a label is the number of strictly smaller labels in the permutation. -/
theorem count_smaller (T : StandardWord n) (i : Fin n) :
    (Finset.univ.filter fun j => T j < T i).card = (T i).val := by
  have e : Finset.Iio (T i) = Finset.univ.filter fun t => t < T i := by ext; simp
  rw [← Fin.card_Iio, e, Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp T (fun t => if t < T i then 1 else 0)

/-- The weak rank counts all labels up to the specified one. -/
theorem count_at_most (T : StandardWord n) (i : Fin n) :
    (Finset.univ.filter fun j => T j ≤ T i).card = (T i).val + 1 := by
  have e : Finset.Iic (T i) = Finset.univ.filter fun t => t ≤ T i := by ext; simp
  rw [← Fin.card_Iic, e, Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp T (fun t => if t ≤ T i then 1 else 0)

/-- Strict order between different letters forces the actual block bijections. -/
theorem refinement_of_order {α : Fin k → ℕ} {w : Fin n → Fin k} {T : StandardWord n}
    (hw : HasContent α w) (h : ∀ i j, w i < w j → T i < T j) : IsRefinement α w T := by
  rw [refinement_iff_mem]
  intro i
  rw [mem_labelBlock, blockStart, blockEnd, ← count_letters hw, ← count_letters hw]
  constructor
  · rw [← count_smaller T i]
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j i
      (Finset.mem_Iio.mp (Finset.mem_filter.mp hj).2)⟩
  · apply Nat.succ_le_iff.mp
    rw [Nat.succ_eq_add_one, ← count_at_most T i]
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Iic.mpr
      (le_of_not_gt fun he => (Finset.mem_filter.mp hj).2.not_gt (h i j he))⟩

/-- Two permutations with the same pairwise comparisons are equal. -/
theorem standardWord_ext {T S : StandardWord n} (h : ∀ i j, T i < T j ↔ S i < S j) : T = S := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  rw [← count_smaller, ← count_smaller]
  exact congrArg Finset.card (Finset.filter_congr fun j _ => h j i)

end LeanSF.QtKostka
