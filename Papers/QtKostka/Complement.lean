module

public import Papers.QtKostka.PairCount
public import Papers.QtKostka.Coordinates

/-!
# Complementing labels

The involution reverses the alphabet without reversing the positions.
In particular it gives a genuine involution on the ambient set of
standard words and a bijection between complementary descent fibers.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ}

/-- Reverse the labels of a permutation. The position of each cell stays fixed. -/
def complementWord (T : StandardWord n) : StandardWord n := T.trans Fin.revPerm

/-- The label at a fixed position is reflected in the ordered alphabet. -/
theorem complementWord_apply (T : StandardWord n) (i : Fin n) :
    complementWord T i = (T i).rev := rfl

/-- The inverse permutation records the position of the reflected letter. -/
theorem complementWord_symm (T : StandardWord n) (i : Fin n) :
    (complementWord T).symm i = T.symm i.rev := rfl

/-- Complementing twice fixes every standard word. -/
theorem complementWord_twice (T : StandardWord n) : complementWord (complementWord T) = T := by
  apply Equiv.ext
  intro i
  exact Fin.rev_rev (T i)

/-- Coordinate reversal is induced by the actual label involution. -/
theorem coordinates_complement (μ : Nat.Partition n) (T : StandardWord n) (j : Fin n) :
    coordinates μ (complementWord T) j = coordinates μ T j.rev := rfl

/-- Relative complement inside the nonbottom positions. -/
noncomputable def complementDescents (μ : Nat.Partition n) (D : Finset (Fin n)) : Finset (Fin n) :=
  descentDomain μ \ D

/-- Complementing a valid descent set twice gives the same set. -/
theorem complementDescents_twice {μ : Nat.Partition n} {D : Finset (Fin n)}
    (h : D ⊆ descentDomain μ) : complementDescents μ (complementDescents μ D) = D := by
  ext i
  simp only [complementDescents, Finset.mem_sdiff]
  exact ⟨fun he => by_contra fun hi => he.2 ⟨he.1, hi⟩, fun hi => ⟨h hi, fun h' => h'.2 hi⟩⟩

/-- All strict and weak descents are nonbottom positions. -/
theorem descents_subset {A : Type*} [LinearOrder A] (μ : Nat.Partition n) (w : Fin n → A) :
    descents μ w ⊆ descentDomain μ ∧ weakDescents μ w ⊆ descentDomain μ :=
  ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩

/-- With no repeated labels, weak descents and strict descents agree. -/
theorem weakDescents_standard (μ : Nat.Partition n) (T : StandardWord n) :
    weakDescents μ T = descents μ T := by
  ext i
  rw [weakDescents, descents, Finset.mem_filter, Finset.mem_filter]
  exact and_congr_right fun hi => (T.injective.ne (lt_lower hi).ne.symm).le_iff_lt

/-- The descent component of Equation (30). -/
theorem descents_complement (μ : Nat.Partition n) (T : StandardWord n) :
    descents μ (complementWord T) = complementDescents μ (descents μ T) := by
  ext i
  rw [descents, complementDescents, descents, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_filter, complementWord_apply, complementWord_apply, Fin.rev_lt_rev]
  refine and_congr_right fun hi => ?_
  rw [and_iff_right hi, not_lt]
  exact ((T.injective.ne (lt_lower hi).ne).le_iff_lt).symm

/-- In each comparison exactly one of the original word and its complement wins. -/
theorem degreePairs_complement (μ : Nat.Partition n) (T : StandardWord n) :
    degreePairs μ (complementWord T) = positionPairs n \ degreePairs μ T := by
  ext p
  rw [mem_degreePairs, Finset.mem_sdiff, mem_degreePairs, complementWord_apply,
    complementWord_apply, Fin.rev_lt_rev]
  simp only [positionPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  refine and_congr_right fun h => ?_
  rw [and_iff_right h, not_lt]
  exact ((T.injective.ne (lt_comparisonIndex μ h).ne).le_iff_lt).symm

/-- The degree of the complement is the full staircase minus the original degree. -/
theorem fillingDegree_complement (μ : Nat.Partition n) (T : StandardWord n) :
    fillingDegree μ (complementWord T) = n.choose 2 - fillingDegree μ T := by
  have h : degreePairs μ T ⊆ positionPairs n := Finset.filter_subset _ _
  rw [fillingDegree_eq_card, fillingDegree_eq_card, degreePairs_complement,
    Finset.card_sdiff_of_subset h, card_positionPairs]

/-- Both parts of the complement formula. -/
theorem complement_degree (μ : Nat.Partition n) (T : StandardWord n) :
    descents μ (complementWord T) = complementDescents μ (descents μ T) ∧
      fillingDegree μ (complementWord T) = n.choose 2 - fillingDegree μ T :=
  ⟨descents_complement μ T, fillingDegree_complement μ T⟩

/-- The set of standard fillings with a fixed descent set. -/
abbrev DescentFiber (μ : Nat.Partition n) (D : Finset (Fin n)) :=
  {T : StandardWord n // descents μ T = D}

/-- The complement is a bijection on the specified fibers. -/
noncomputable def complementFiber {μ : Nat.Partition n} {D : Finset (Fin n)}
    (h : D ⊆ descentDomain μ) : DescentFiber μ D ≃ DescentFiber μ (complementDescents μ D) where
  toFun T := ⟨complementWord T.val, by rw [descents_complement, T.property]⟩
  invFun T := ⟨complementWord T.val, by rw [descents_complement, T.property,
    complementDescents_twice h]⟩
  left_inv T := Subtype.ext (complementWord_twice T.val)
  right_inv T := Subtype.ext (complementWord_twice T.val)

end LeanSF.QtKostka
