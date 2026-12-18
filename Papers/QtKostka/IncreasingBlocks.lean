module

public import Papers.QtKostka.StrictBasis
public import Papers.QtKostka.SortedRelations

/-!
# Lemma 5.1 for the actual induced module

The field is the binary cyclotomic field of the paper. We use the
basis of the induced tensor product defined by the row products and
the action of its presented generators by left multiplication.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}

/-- The simple operators of the induced module in the field of the paper. -/
noncomputable def permutationOperators (n : ℕ) (α : Fin k → ℕ)
    (i : Fin (n-1)) : Module.End (ColorField n) (InducedModule n α (tau n)) :=
  inducedAction n α (tau n) (TypeAHecke.generator n (tau n) i)

/-- Statement of Lemma 5.1, using the actual sign quotient and all strict word classes. -/
def IncreasingBlocks : Prop :=
  ∀ (n k l : ℕ) (α : Fin k → ℕ) (β : Fin l → ℕ) (hα : IsWeakComposition n α),
    IsWeakComposition n β →
    ∃ b : Module.Basis (StrictWords n α β) (ColorField n)
      (SignQuotient β (permutationOperators n α)),
      ∀ x, b x = (signRelations β (permutationOperators n α)).mkQ
        (inducedBasis hα (tau n) x.val)

/-- In the prescribed induced representation the indicated classes form a basis. -/
theorem increasingBlocks : IncreasingBlocks := by
  intro n k l α β hα hβ
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  have h := isWordAction_induced hα (tau n)
  exact ⟨h.strictBasis one_add_tau_ne_zero hβ, h.strictBasis_apply one_add_tau_ne_zero hβ⟩

/-- The associated dimension identity for every pair of weak compositions. -/
theorem finrank_permutation_sign (hα : IsWeakComposition n α) (hβ : IsWeakComposition n β) :
    Module.finrank (ColorField n) (SignQuotient β (permutationOperators n α)) =
      Fintype.card (StrictWords n α β) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  obtain ⟨b,_⟩ := increasingBlocks n k l α β hα hβ
  exact Module.finrank_eq_card_basis b

/-- The same class basis in the explicit word realization for applying the sorting element. -/
noncomputable def strictWordBasis (α : Fin k → ℕ) (hβ : IsWeakComposition n β) :
    Module.Basis (StrictWords n α β) (ColorField n)
      (SignQuotient β (wordGenerator (n := n) α (tau n))) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  exact (isWordAction_generators n α (tau n)).strictBasis one_add_tau_ne_zero hβ

/-- The value of the explicit basis at any strictly increasing index. -/
theorem strictWordBasis_apply (hβ : IsWeakComposition n β) (x : StrictWords n α β) :
    strictWordBasis α hβ x = (signRelations β (wordGenerator (n := n) α (tau n))).mkQ
      (wordBasis (ColorField n) n α x.val) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  exact (isWordAction_generators n α (tau n)).strictBasis_apply one_add_tau_ne_zero hβ x

end LeanSF.QtKostka
