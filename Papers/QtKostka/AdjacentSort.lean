module

public import Papers.QtKostka.WordMoments
public import Papers.QtKostka.InternalSwitch

/-!
# One adjacent inversion in a word

The swap acts on positions. In terms of the original positions the
set of inversions loses exactly the indicated pair, even with repeated
letters. Equal letters keep their relative order in the standardization.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {w : Fin n → Fin k} {i : Fin (n-1)}

/-- The adjacent position permutation at index i. -/
def positionSwap (i : Fin (n-1)) : StandardWord n :=
  Equiv.swap (smallLetter i) (largeLetter i)

/-- The word after interchanging its two neighboring entries. -/
def swapAdjacentPositions (i : Fin (n-1)) (w : Fin n → Fin k) : Fin n → Fin k :=
  w ∘ positionSwap i

/-- The two indicated positions are neighbors in the natural order. -/
theorem position_neighbors (i : Fin (n-1)) :
    KeyNeighbors (id : Fin n → Fin n) (smallLetter i) (largeLetter i) := by
  refine ⟨smallLetter_lt i, ?_⟩
  intro j h
  exact Nat.le_of_lt_succ h

/-- The two possible changes in comparisons of positions under this transposition. -/
theorem positionSwap_lt (i : Fin (n-1)) (a b : Fin n) :
    positionSwap i a < positionSwap i b ↔
      (a = largeLetter i ∧ b = smallLetter i) ∨
      (a < b ∧ ¬ (a = smallLetter i ∧ b = largeLetter i)) :=
  (position_neighbors i).swap_iff Function.injective_id a b

/-- The inversion set cardinality expressed using an arbitrary permutation of positions. -/
theorem inversions_reindex (w : Fin n → Fin k) (T : StandardWord n) :
    ordinaryInversions (w ∘ T) = (orderInversions T.symm w).card := by
  rw [ordinaryInversions_sum, orderInversions, Finset.card_filter,
    show (Finset.univ : Finset (Fin n × Fin n)) = Finset.univ ×ˢ Finset.univ by
      ext; simp, Finset.sum_product, Finset.sum_comm]
  apply Fintype.sum_equiv T
  intro j
  apply Fintype.sum_equiv T
  intro a
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- The ordinary inversion count as the size of a set of ordered pairs. -/
theorem ordinaryInversions_eq_order (w : Fin n → Fin k) :
    ordinaryInversions w = (orderInversions id w).card :=
  inversions_reindex w (Equiv.refl _)

/-- A decreasing adjacent pair contributes exactly the one inversion removed. -/
theorem swapAdjacentPositions_inversions (h : w (largeLetter i) < w (smallLetter i)) :
    ordinaryInversions (swapAdjacentPositions i w) + 1 = ordinaryInversions w := by
  have he : orderInversions (positionSwap i) w =
      (orderInversions id w).erase (smallLetter i, largeLetter i) := by
    ext p
    obtain ⟨a,b⟩ := p
    rw [mem_orderInversions, positionSwap_lt, Finset.mem_erase, mem_orderInversions]
    simp only [id_eq, ne_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩ | ⟨hab, hn⟩, hw⟩
      · exact (h.not_gt hw).elim
      · exact ⟨hn, hab, hw⟩
    · exact fun hh => ⟨.inr ⟨hh.2.1, hh.1⟩, hh.2.2⟩
  have hs : (positionSwap i).symm = positionSwap i := Equiv.symm_swap _ _
  rw [swapAdjacentPositions, inversions_reindex, hs, he, ordinaryInversions_eq_order w]
  exact Finset.card_erase_add_one (mem_orderInversions.mpr ⟨smallLetter_lt i, h⟩)

/-- The stable ranks change by the transposition on the right. -/
theorem standardize_swapAdjacentPositions (h : w (smallLetter i) ≠ w (largeLetter i)) :
    standardize (swapAdjacentPositions i w) = (positionSwap i).trans (standardize w) := by
  apply standardWord_ext
  intro a b
  rw [standardize_lt, Equiv.trans_apply, Equiv.trans_apply, standardize_lt]
  simp only [swapAdjacentPositions, Function.comp_apply]
  refine or_congr Iff.rfl (and_congr_right fun he => ?_)
  have hn : ¬ (a = smallLetter i ∧ b = largeLetter i) := by
    rintro ⟨rfl, rfl⟩
    simp only [positionSwap, Equiv.swap_apply_left, Equiv.swap_apply_right] at he
    exact h he.symm
  have hm : ¬ (a = largeLetter i ∧ b = smallLetter i) := by
    rintro ⟨rfl, rfl⟩
    simp only [positionSwap, Equiv.swap_apply_left, Equiv.swap_apply_right] at he
    exact h he
  rw [positionSwap_lt, or_iff_right hm, and_iff_left hn]

end LeanSF.QtKostka
