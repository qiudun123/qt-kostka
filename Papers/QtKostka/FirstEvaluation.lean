module

public import Papers.QtKostka.FirstDegree

/-!
# Evaluation in the proof of the first positions lemma

Make explicit the vanishing, single-coordinate tests and the
calculation at the least nonzero coefficient.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace

variable {n : ℕ} {lam : Nat.Partition n} {K A : Type*} [Field K] [Fintype A]

/-- Pairing with the indicator of a singleton returns the corresponding value. -/
theorem pairing_single [DecidableEq A] (f : A → K) (a : A) :
    pairing K A f (Pi.single a 1) = f a := dotProduct_single_one f a

variable [LinearOrder A]

/-- A member of the space is zero if it vanishes on the entire first set. -/
theorem vanish_first {V : Submodule K (A → K)} {f : A → K} (hf : f ∈ V)
    (h : ∀ a ∈ firstPositions V, f a = 0) : f = 0 := by
  by_contra he
  obtain ⟨a,ha⟩ := exists_first he
  exact ha.1 (h a (mem_firstPositions.mpr ⟨f,hf,ha⟩))

/-- Evaluate at the least index with nonzero coefficient. -/
theorem leading_evaluation (v : A → A → K) (c : A → K) (j : A)
    (hv : ∀ a, IsFirst (v a) a) (hc : ∀ i, i < j → c i = 0) (hj : c j ≠ 0) :
    (∑ i, c i • v i) j = c j * v j j ∧ c j * v j j ≠ 0 := by
  refine ⟨?_,mul_ne_zero hj (hv j).1⟩
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rfl
  · intro i _ hi
    rw [Pi.smul_apply,smul_eq_mul]
    rcases hi.lt_or_gt with h | h
    · rw [hc i h,zero_mul]
    · rw [(hv i).2 _ h,mul_zero]

/-- Only one summand can survive if a first and last position agree. -/
theorem pairing_first_last {a : A} {f g : A → K} (hf : IsFirst f a) (hg : IsLast g a) :
    pairing K A f g = f a * g a := by
  rw [pairing_apply,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  intro b _ h
  rcases h.lt_or_gt with hb | hb
  · rw [hf.2 _ hb,zero_mul]
  · rw [hg.2 _ hb,mul_zero]

/-- The complementary first and last sets have total size equal to that of the chain. -/
theorem first_last_card (V : Submodule K (A → K)) :
    (firstPositions V).card + (lastPositions (orthogonal V)).card = Fintype.card A := by
  rw [lastPositions_orthogonal,Finset.card_add_card_compl]

end LeanSF.QtKostka
