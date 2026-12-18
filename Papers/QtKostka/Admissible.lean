module

public import Papers.QtKostka.ArtinCode
public import Papers.QtKostka.FirstInvariant

/-!
# Admissible sequences

The defining inequalities refer to an ordinary sequence of nonnegative
integers. We also store sequences in the finite Artin staircase, and prove
that the storage bound does not cut down Definition 2.4.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {e : Fin n → ℕ} {a : Fin k} {i j : Fin n}

/-- Weak increase along each label block, together with its upper bound. -/
def IsAdmissible (α : Fin k → ℕ) (e : Fin n → ℕ) : Prop :=
  ∀ a, MonotoneOn e (↑(labelBlock n α a) : Set (Fin n)) ∧
    ∀ i ∈ labelBlock n α a, e i ≤ n - blockEnd α a

/-- Ordinary integer entries of a finite Artin exponent. -/
def artinPowers (e : ArtinExponent n) (i : Fin n) : ℕ := (e i).val

/-- Definition 2.4 in finite coordinates. -/
abbrev Admissible (n : ℕ) (α : Fin k → ℕ) :=
  {e : ArtinExponent n // IsAdmissible α (artinPowers e)}

/-- Total degree of an ordinary exponent vector. -/
def exponentSum (e : Fin n → ℕ) : ℕ := ∑ i, e i

/-- Weight of an admissible exponent. -/
def admissibleWeight (e : Admissible n α) : ℕ := exponentSum (artinPowers e.val)

/-- The numerical power at a specified label satisfies its sharper staircase bound. -/
theorem IsAdmissible.artin_bound (h : IsAdmissible α e) (hα : IsWeakComposition n α)
    (i : Fin n) : e i < n - i.val := by
  obtain ⟨a, ha⟩ := exists_block_letter hα i
  have he := (h a).2 i ha
  have hi := (mem_labelBlock.mp ha).2
  have hn := blockEnd_le hα a
  omega

/-- Every ordinary admissible vector has its exact finite encoding. -/
def admissibleOf (hα : IsWeakComposition n α) (he : IsAdmissible α e) : Admissible n α :=
  ⟨fun i => ⟨e i, he.artin_bound hα i⟩, he⟩

/-- The encoding does not change any entry. -/
theorem admissibleOf_apply (hα : IsWeakComposition n α) (he : IsAdmissible α e) :
    artinPowers (admissibleOf hα he).val = e := rfl

/-- A block is an interval, including all standard labels between two of its members. -/
theorem labelBlock_between (hi : i ∈ labelBlock n α a) (hj : j ∈ labelBlock n α a)
    {u : Fin n} (hl : i ≤ u) (hr : u ≤ j) : u ∈ labelBlock n α a :=
  mem_labelBlock.mpr ⟨(mem_labelBlock.mp hi).1.trans hl,
    lt_of_le_of_lt hr (mem_labelBlock.mp hj).2⟩

/-- Conventional standardization means that the inverse permutation is
increasing on every label block. -/
theorem standardize_block_strict {w : Fin n → Fin k} (hw : HasContent α w)
    (hi : i ∈ labelBlock n α a) (hj : j ∈ labelBlock n α a) (hij : i < j) :
    (standardize w).symm i < (standardize w).symm j := by
  have h := refinement_iff_mem.mp (standardize_refines hw)
  have he (u : Fin n) (hu : u ∈ labelBlock n α a) : w ((standardize w).symm u) = a := by
    have hl := h ((standardize w).symm u)
    rw [Equiv.apply_symm_apply] at hl
    exact labelBlock_unique hl hu
  have ht : standardize w ((standardize w).symm i) < standardize w ((standardize w).symm j) := by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hij
  rw [standardize_lt, he i hi, he j hj] at ht
  exact (ht.resolve_left (lt_irrefl _)).2

/-- For a standardized word, each larger label appearing before i
lies strictly beyond the end of the block of i. -/
theorem largerBefore_block {w : Fin n → Fin k} (hw : HasContent α w)
    (hi : i ∈ labelBlock n α a) (hj : j ∈ largerBefore (standardize w) i) :
    blockEnd α a ≤ j.val := by
  obtain ⟨hl, hr⟩ := Finset.mem_filter.mp hj
  have hij := Finset.mem_Ioi.mp hl
  by_contra! h
  have hm : j ∈ labelBlock n α a := mem_labelBlock.mpr
    ⟨(mem_labelBlock.mp hi).1.trans hij.le, h⟩
  exact hr.not_ge (standardize_block_strict hw hi hm hij).le

/-- An ordinary bound for the number of later-block labels. -/
theorem largerBefore_bound {w : Fin n → Fin k} (hw : HasContent α w)
    (hi : i ∈ labelBlock n α a) :
    (largerBefore (standardize w) i).card ≤ n - blockEnd α a := by
  rw [← Nat.card_Ico]
  apply Finset.card_le_card_of_injOn Fin.val
  · intro j hj
    exact Finset.mem_Ico.mpr ⟨largerBefore_block hw hi hj, j.isLt⟩
  · exact Fin.val_injective.injOn

/-- The code of a standardized word satisfies all the inequalities in Definition 2.4. -/
theorem standardize_admissible {w : Fin n → Fin k} (hw : HasContent α w) :
    IsAdmissible α (artinPowers (artinCode (standardize w))) := by
  intro a
  refine ⟨?_, fun i hi => largerBefore_bound hw hi⟩
  intro i hi j hj hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  apply Finset.card_le_card
  intro u hu
  have hl := (mem_labelBlock.mp hj).2.trans_le (largerBefore_block hw hi hu)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr hl,
    (Finset.mem_filter.mp hu).2.trans (standardize_block_strict hw hi hj h)⟩

end LeanSF.QtKostka
