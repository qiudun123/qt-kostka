module

public import Papers.QtKostka.LabelBlocks
public import Papers.QtKostka.Standardization
public import Papers.QtKostka.ExchangeDescent
public import Papers.QtKostka.WordSort

/-!
# Internal switches connect all refinements

Sort the ranks assigned by a refinement into the ranks of the increasing
refinement. Every adjacent inversion has its two labels in one block.
The inversion count is taken relative to the actual standardized word.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {w : Fin n → Fin k} {T : StandardWord n}

/-- Every internal switch preserves the word refined by the permutation. -/
theorem IsRefinement.adjacent {i : Fin (n - 1)} (h : IsRefinement α w T)
    (hi : Internal α i) : IsRefinement α w (adjacentWord i T) := by
  obtain ⟨a, hs, hl⟩ := hi
  rw [refinement_iff_mem] at h ⊢
  intro j
  change Equiv.swap (smallLetter i) (largeLetter i) (T j) ∈ _
  have hj := h j
  rw [Equiv.swap_apply_def]
  split_ifs with he he
  · rw [he] at hj
    rw [labelBlock_unique hj hs]
    exact hl
  · rw [he] at hj
    rw [labelBlock_unique hj hl]
    exact hs
  · exact hj

/-- Neighboring ranks in a permutation differ by one and give a simple index. -/
theorem simple_of_neighbors {a b : Fin n} (h : KeyNeighbors T a b) :
    ∃ i : Fin (n - 1), T a = smallLetter i ∧ T b = largeLetter i := by
  have hab := h.1
  let c : Fin n := ⟨(T a).val + 1, by omega⟩
  have hl : T a < c := Nat.lt_succ_self _
  have hc : T b = c := by
    apply le_antisymm
    · by_contra! he
      have hh := h.2 (T.symm c) (by rw [T.apply_symm_apply]; exact he)
      rw [T.apply_symm_apply] at hh
      exact hl.not_ge hh
    · exact hab
  exact ⟨⟨(T a).val, by omega⟩, Fin.ext rfl, hc⟩

/-- Any inversion relative to the increasing refinement lies inside a letter block. -/
theorem refinement_inversion {a b : Fin n} (h : IsRefinement α w T)
    (hab : T a < T b) (he : standardize w b < standardize w a) : w a = w b ∧ b < a := by
  rcases (standardize_lt w b a).mp he with h' | ⟨e, h'⟩
  · exact (hab.not_ge (h.lt h').le).elim
  · exact ⟨e.symm, h'⟩

/-- One internal index decreases the inversion set unless the word is already sorted. -/
theorem internal_inversion (h : IsRefinement α w T)
    (hne : (orderInversions T (standardize w)).Nonempty) :
    ∃ i : Fin (n - 1), Internal α i ∧
      orderInversions (adjacentWord i T) (standardize w) ⊂ orderInversions T (standardize w) := by
  obtain ⟨a, b, hk, hr⟩ := exists_neighbor_inversion T.injective hne
  obtain ⟨ha, hb⟩ := mem_orderInversions.mp hr
  obtain ⟨i, hi, hj⟩ := simple_of_neighbors hk
  have hw := (refinement_inversion h ha hb).1
  have he : ⇑(adjacentWord i T) = swapKey T a b := by
    funext j
    change Equiv.swap (smallLetter i) (largeLetter i) (T j) = T (Equiv.swap a b j)
    rw [← hi, ← hj, T.injective.map_swap]
  refine ⟨i, ⟨w a, ?_, ?_⟩, ?_⟩
  · rw [← hi]
    exact refinement_iff_mem.mp h a
  · rw [← hj, hw]
    exact refinement_iff_mem.mp h b
  · rw [he]
    exact orderInversions_swap T.injective hk hb

/-- A single transposition internal to this weak composition. -/
def InternalStep (α : Fin k → ℕ) (T U : StandardWord n) : Prop :=
  ∃ i, Internal α i ∧ U = adjacentWord i T

/-- An internal move can be reversed using the same index. -/
theorem internalStep_symm {U : StandardWord n} (h : InternalStep α T U) : InternalStep α U T := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, hi, (switchLetters_twice _ _ _).symm⟩

/-- Every refinement can be sorted to the standardized filling by internal switches alone. -/
theorem refinement_path (h : IsRefinement α w T) :
    Relation.ReflTransGen (InternalStep α) T (standardize w) := by
  generalize hx : (orderInversions T (standardize w)).card = m
  induction m using Nat.strong_induction_on generalizing T with
  | h m ih =>
    rcases (orderInversions T (standardize w)).eq_empty_or_nonempty with hem | hne
    · have e := standardWord_ext
        (same_order_of_no_inversions T.injective (standardize w).injective hem)
      rw [e]
    · obtain ⟨i, hi, hs⟩ := internal_inversion h hne
      exact .head ⟨i, hi, rfl⟩ (ih _ ((Finset.card_lt_card hs).trans_eq hx) (h.adjacent hi) rfl)

end LeanSF.QtKostka
