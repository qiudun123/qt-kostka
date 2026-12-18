module

public import Papers.QtKostka.Yamanouchi

/-!
# Signed coefficients for shifted contents

Add the strictly decreasing staircase to the multiplicity vector.
An adjacent interchange of the resulting exponents reverses the
coefficient. A word satisfying the suffix condition already has its
exponents in strict order.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k}

/-- The exponent seen when the word monomial is multiplied by the staircase monomial. -/
def shiftedCounts (w : Fin n → Fin k) (a : Fin k) : ℕ :=
  suffixCount w 0 a + a.rev.val

/-- The multiplicity of a letter in the word exponent. -/
theorem suffixCount_zero (w : Fin n → Fin k) (a : Fin k) :
    suffixCount w 0 a = wordExponent w a := by
  simp [wordExponent_apply,suffixCount]

/-- The exponent in the polynomial model. -/
theorem shiftedCounts_exponent (w : Fin n → Fin k) :
    wordExponent w + alphabetExponent (fun i : Fin k => i.rev.val) =
      alphabetExponent (shiftedCounts w) := by
  ext a
  simp [shiftedCounts,suffixCount_zero]

/-- The signed multiplicity for a prescribed strictly decreasing exponent vector. -/
noncomputable def staircaseSign (r : Fin k → ℕ) (w : Fin n → Fin k) : ℚ :=
  ∑ σ : Equiv.Perm (Fin k), if shiftedCounts w = r ∘ σ then
    ((Equiv.Perm.sign σ : ℤ) : ℚ) else 0

/-- Exchanging two shifted counts reverses the sign, also when the coefficient is zero. -/
theorem staircaseSign_swap (r : Fin k → ℕ) {a b : Fin k} (hab : a ≠ b)
    (h : shiftedCounts v = shiftedCounts w ∘ Equiv.swap a b) :
    staircaseSign r v = -staircaseSign r w := by
  rw [staircaseSign,staircaseSign,← Finset.sum_neg_distrib]
  symm
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a b))
  intro σ
  have he : shiftedCounts v = r ∘ (σ * Equiv.swap a b) ↔ shiftedCounts w = r ∘ σ := by
    rw [h]
    constructor
    · intro e
      apply (Equiv.swap a b).surjective.injective_comp_right
      exact e
    · intro e
      exact congrArg (fun u : Fin k → ℕ => u ∘ Equiv.swap a b) e
  simp only [Equiv.coe_mulRight,he,map_mul,Equiv.Perm.sign_swap hab, mul_neg, mul_one,
    Units.val_neg, Int.cast_neg]
  split <;> simp

/-- The shifted counts of every Yamanouchi word are strictly decreasing. -/
theorem Yamanouchi.strictAnti (hw : Yamanouchi w) : StrictAnti (shiftedCounts w) := by
  suffices StrictMono (fun a => OrderDual.toDual (shiftedCounts w a)) from this
  rw [strictMono_iff_adjacent]
  intro j
  change shiftedCounts w (right j) < shiftedCounts w (left j)
  exact Nat.add_lt_add_of_le_of_lt ((yamanouchi_iff w).mp hw 0 j)
    (show (right j).rev.val < (left j).rev.val from Fin.rev_strictAnti (left_lt_right j))

/-- A weakly decreasing content admits only the identity permutation. -/
theorem staircaseSign_of_strictAnti (r : Fin k → ℕ) (hr : StrictAnti r)
    (hw : StrictAnti (shiftedCounts w)) :
    staircaseSign r w = if shiftedCounts w = r then 1 else 0 := by
  have he (σ : Equiv.Perm (Fin k)) :
      shiftedCounts w = r ∘ σ ↔ σ = 1 ∧ shiftedCounts w = r := by
    constructor
    · exact fun h => strictAnti_perm_eq r _ hr hw σ h.symm
    · rintro ⟨rfl,h⟩
      exact h
  rw [staircaseSign]
  simp only [he]
  by_cases h : shiftedCounts w = r <;> simp [h]

/-- Matching a partition exponent on its natural alphabet means exactly the requested content. -/
theorem shiftedCounts_partition (lam : Nat.Partition n) (u : Fin n → Fin (partitionLength lam)) :
    shiftedCounts u = partitionAlternantExponent lam (partitionLength lam) ↔
      HasContent (partitionRow lam) u := by
  rw [funext_iff]
  simp only [shiftedCounts,partitionAlternantExponent,partitionPaddedRow_fin,
    Nat.add_right_cancel_iff,suffixCount_zero,wordExponent_apply,HasContent]

/-- A Yamanouchi word survives with coefficient one precisely at its own partition. -/
theorem staircaseSign_yamanouchi (lam : Nat.Partition n)
    {u : Fin n → Fin (partitionLength lam)} (hu : Yamanouchi u) :
    staircaseSign (partitionAlternantExponent lam (partitionLength lam)) u =
      if HasContent (partitionRow lam) u then 1 else 0 := by
  rw [staircaseSign_of_strictAnti _ (partitionAlternantExponent_strictAnti _ _) hu.strictAnti]
  simp only [shiftedCounts_partition]

end LeanSF.QtKostka
