module

public import Papers.QtKostka.SortedBlocks

/-!
# The two types of sign relation on word vectors

The only use of characteristic two here is that subtraction and
addition give the same difference. We work with any actual basis
satisfying (63) so both the tensor and word realizations are covered.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : Module.Basis (ContentWords n α) K V} {U : Fin (n-1) → Module.End K V}
    {t : K} {w : ContentWords n α} {i : Fin (n-1)}

/-- The three branches of (63) relative to a prescribed basis. -/
def IsWordAction (B : Module.Basis (ContentWords n α) K V) (t : K)
    (U : Fin (n-1) → Module.End K V) : Prop :=
  ∀ i w, U i (B w) = wordRule t (w.val (smallLetter i)) (w.val (largeLetter i))
    (B w) (B (wordStep i w))

/-- The explicit position generators obey the word rule. -/
theorem isWordAction_generators (n : ℕ) (α : Fin k → ℕ) (t : K) :
    IsWordAction (wordBasis K n α) t (wordGenerator α t) := wordGenerator_basis t

/-- The generators of the induced tensor product obey it in the row basis. -/
theorem isWordAction_induced (hα : IsWeakComposition n α) (t : K) :
    IsWordAction (inducedBasis hα t) t
      (fun i => inducedAction n α t (TypeAHecke.generator n t i)) :=
  inducedAction_basis hα t

/-- On a binary vector space the negative of any vector is itself. -/
theorem binary_vector_neg (K : Type*) [Field K] [CharP K 2] [Module K V] (v : V) :
    -v = v := by
  rw [← neg_one_smul K v, CharTwo.neg_eq, one_smul]

variable [CharP K 2]

/-- At a rise the generating relation is exactly the difference of the two basis vectors. -/
theorem IsWordAction.sign_rise (h : IsWordAction B t U)
    (hr : w.val (smallLetter i) < w.val (largeLetter i)) :
    U i (B w) + B w = B w - B (wordStep i w) := by
  rw [h i w, wordRule_lt t hr, sub_eq_add_neg, binary_vector_neg K, add_comm]

/-- At the reverse descent it is the same difference multiplied by t. -/
theorem IsWordAction.sign_fall (h : IsWordAction B t U)
    (hf : w.val (largeLetter i) < w.val (smallLetter i)) :
    U i (B w) + B w = t • (B (wordStep i w) - B w) := by
  rw [h i w, wordRule_gt t hf, sub_smul, one_smul, add_right_comm, sub_add_cancel,
    sub_eq_add_neg, binary_vector_neg K, smul_add, add_comm]

/-- The two generators yield the same relation after the displayed rescaling. -/
theorem IsWordAction.sign_reverse (h : IsWordAction B t U) (ht : t ≠ 0)
    (hr : w.val (smallLetter i) < w.val (largeLetter i)) :
    t⁻¹ • (U i (B (wordStep i w)) + B (wordStep i w)) = U i (B w) + B w := by
  have hf : (wordStep i w).val (largeLetter i) < (wordStep i w).val (smallLetter i) := by
    rw [wordStep_large, wordStep_small]
    exact hr
  rw [h.sign_fall hf, wordStep_twice, inv_smul_smul₀ ht, h.sign_rise hr]

omit [CharP K 2] in
/-- At equal letters the generator is a scalar times the word vector. -/
theorem IsWordAction.sign_equal (h : IsWordAction B t U)
    (he : w.val (smallLetter i) = w.val (largeLetter i)) :
    U i (B w) + B w = (1+t) • B w := by
  rw [h i w, he, wordRule_eq, add_smul, one_smul, add_comm]

end LeanSF.QtKostka
