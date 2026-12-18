module

public import Papers.QtKostka.ExchangeFamily
public import Papers.QtKostka.SegmentValue
public import Papers.QtKostka.Restriction

/-!
# Adjacent switches and descent order

The only way to gain a descent is to exchange the two actual letters
along its vertical edge. The power labels of this edge then force the
off-diagonal coefficient to vanish.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {μ : Nat.Partition n} {i : Fin (n - 1)} {T : StandardWord n}

/-- The simple transposition acting on entries. -/
def adjacentWord (i : Fin (n - 1)) (T : StandardWord n) : StandardWord n :=
  switchLetters (smallLetter i) (largeLetter i) T

/-- The change of a single strict comparison. -/
theorem adjacent_comparison (i : Fin (n - 1)) (a b : Fin n) :
    (Equiv.swap (smallLetter i) (largeLetter i) b <
      Equiv.swap (smallLetter i) (largeLetter i) a ∧ ¬ b < a) ↔
      a = smallLetter i ∧ b = largeLetter i := by
  have he : (largeLetter i).val = (smallLetter i).val + 1 := rfl
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The first set difference in the proof of Proposition 4.3. -/
theorem gain_descent {j : Fin n} (hj : j ∈ descentDomain μ) :
    j ∈ descents μ (adjacentWord i T) \ descents μ T ↔
    T j = smallLetter i ∧ T (lower μ j) = largeLetter i := by
  simp only [Finset.mem_sdiff, descents, Finset.mem_filter, hj, true_and]
  exact adjacent_comparison i _ _

/-- The second set difference in the proof of Proposition 4.3. -/
theorem lose_descent {j : Fin n} (hj : j ∈ descentDomain μ) :
    j ∈ descents μ T \ descents μ (adjacentWord i T) ↔
    T j = largeLetter i ∧ T (lower μ j) = smallLetter i := by
  have h := gain_descent (i := i) (T := adjacentWord i T) hj
  rw [show adjacentWord i (adjacentWord i T) = T from switchLetters_twice _ _ _] at h
  rw [h]
  change (Equiv.swap (smallLetter i) (largeLetter i) (T j) = _ ∧
    Equiv.swap (smallLetter i) (largeLetter i) (T (lower μ j)) = _) ↔ _
  rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left,
    Equiv.swap_apply_right]

/-- Actual coordinates on any downward edge of the diagram. -/
theorem coordinates_lower (T : StandardWord n) {j : Fin n} (hj : j ∈ descentDomain μ) :
    coordinates μ T (T (lower μ j)) = tau n * coordinates μ T (T j) := by
  rw [coordinates_apply, T.symm_apply_apply, coordinates_apply, T.symm_apply_apply,
    boxLabel_lower hj, pow_succ']

/-- With the hatted operator the order of the descent words is reversed. -/
def beforeCut (rev : Bool) (D E : Finset (Fin n)) : Prop :=
  if rev then descentKey E < descentKey D else descentKey D < descentKey E

/-- Weak comparison followed by strict comparison, for either orientation. -/
theorem beforeCut_of_not_before {rev : Bool} {D E F : Finset (Fin n)}
    (h : ¬ beforeCut rev D E) (h' : beforeCut rev D F) : beforeCut rev E F := by
  cases rev
  · exact lt_of_le_of_lt (not_lt.mp h) h'
  · exact lt_of_lt_of_le h' (not_lt.mp h)

/-- A changed descent word is strictly ordered in one of the two directions. -/
theorem beforeCut_cases (rev : Bool) {D E : Finset (Fin n)} (hne : D ≠ E) :
    beforeCut rev D E ∨ beforeCut rev E D := by
  have h := lt_or_gt_of_ne ((descentKey_injective n).ne hne)
  cases rev
  · exact h
  · exact h.symm

/-- The coordinate implication in both lines of (39). -/
theorem adjacent_vertical {rev : Bool}
    (h : beforeCut rev (descents μ T) (descents μ (adjacentWord i T))) :
    coordinates μ T (toLetter rev i) = tau n * coordinates μ T (fromLetter rev i) := by
  cases rev
  · obtain ⟨j, _, ha, hb⟩ := descentKey_lt_iff.mp h
    have hj := (Finset.mem_filter.mp hb).1
    obtain ⟨hl, hr⟩ := (gain_descent (i := i) (T := T) hj).mp (Finset.mem_sdiff.mpr ⟨hb, ha⟩)
    have ht := coordinates_lower T hj
    rw [hr, hl] at ht
    exact ht
  · obtain ⟨j, _, ha, hb⟩ := descentKey_lt_iff.mp h
    have hj := (Finset.mem_filter.mp hb).1
    obtain ⟨hl, hr⟩ := (lose_descent (i := i) (T := T) hj).mp (Finset.mem_sdiff.mpr ⟨hb, ha⟩)
    have ht := coordinates_lower T hj
    rw [hr, hl] at ht
    exact ht

/-- The zero moving coefficient in (39), stated directly on functions. -/
theorem fillingOperator_vertical {rev : Bool}
    (h : coordinates μ T (toLetter rev i) = tau n * coordinates μ T (fromLetter rev i))
    (f : StandardWord n → ColorField n) : fillingOperator μ rev i f T = tau n * f T := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact exchange_vertical ((coordinates_injective μ T).ne (fromLetter_ne rev i)) h
    (f T) (f (switchLetters (fromLetter rev i) (toLetter rev i) T))

/-- Vanishing on the initial part of either oriented order is preserved. -/
theorem fillingOperator_vanish {rev : Bool} {D : Finset (Fin n)}
    {f : StandardWord n → ColorField n}
    (hf : ∀ U : StandardWord n, beforeCut rev (descents μ U) D → f U = 0)
    (i : Fin (n - 1)) (T : StandardWord n) (hT : beforeCut rev (descents μ T) D) :
    fillingOperator μ rev i f T = 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  by_cases h : beforeCut rev (descents μ T) (descents μ (adjacentWord i T))
  · rw [fillingOperator_vertical (adjacent_vertical h), hf T hT, mul_zero]
  · have hv := hf _ (beforeCut_of_not_before h hT)
    rw [(fillingOperator_apply μ rev i f T).2, hf T hT, show
      f (switchLetters (smallLetter i) (largeLetter i) T) = 0 from hv]
    simp

end LeanSF.QtKostka
