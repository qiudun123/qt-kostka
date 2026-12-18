module

public import Papers.QtKostka.SpechtSign
public import Papers.QtKostka.SortingComponents
public import Papers.QtKostka.PermutationRank

/-!
# Ranks and dimensions via Specht decomposition

Use one index for each copy of an actual Specht module. Both the
rank of the sorting map and the dimension of the sign quotient are
then additive over the same equivariant direct sum.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke Module
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}
    {m : Nat.Partition n → ℕ} {e : V ≃ₗ[ColorField n] SpechtCopies m}

/-- A flat index for the finite family of copies. -/
abbrev CopyIndex (m : Nat.Partition n → ℕ) := Σ ν, Fin (m ν)

/-- Bundle the two subscripts of a finite direct sum into one index. -/
noncomputable def flattenCopies (m : Nat.Partition n → ℕ) :
    SpechtCopies m ≃ₗ[ColorField n] (∀ j : CopyIndex m, SpechtSpace j.1) :=
  (LinearEquiv.piCurry (ColorField n) (fun ν (_ : Fin (m ν)) => SpechtSpace ν)).symm

/-- The flattened decomposition intertwines all simple generators. -/
theorem flattenCopies_action
    (he : ∀ p v ν i, e (ρ p v) ν i = spechtAction ν p (e v ν i))
    (i : Fin (n-1)) (v : V) (j : CopyIndex m) :
    (e.trans (flattenCopies m)) (ρ (generator n (tau n) i) v) j =
      spechtOperators j.1 i ((e.trans (flattenCopies m)) v j) :=
  he _ _ _ _

/-- Sign quotient dimension from an equivariant direct-sum isomorphism. -/
theorem signDimension_copies {l : ℕ} {β : Fin l → ℕ}
    (he : ∀ p v ν i, e (ρ p v) ν i = spechtAction ν p (e v ν i))
    (hβ : IsWeakComposition n β) :
    finrank (ColorField n) (SignQuotient β (fun i => ρ (generator n (tau n) i))) =
      ∑ ν, m ν * kostkaCount ν.conjugate β := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : ∀ j : CopyIndex m, AddCommGroup (SpechtSpace j.1) := fun _ => inferInstance
  let _ : ∀ j : CopyIndex m, Module (ColorField n) (SpechtSpace j.1) := fun _ => inferInstance
  let _ : ∀ j : CopyIndex m, Module.Finite (ColorField n) (SpechtSpace j.1) :=
    fun j => finite_specht j.1
  have H := signComponentsEquiv (W := fun j : CopyIndex m => SpechtSpace j.1)
    (A := fun j : CopyIndex m => spechtOperators j.1)
    (U := fun i => ρ (generator n (tau n) i)) (e := e.trans (flattenCopies m))
    (flattenCopies_action (ρ := ρ) (e := e) he) β
  rw [H.finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma]
  simp only [finrank_specht_sign _ hβ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Rank of the sorting map from the same direct sum, preserving the recorded factors. -/
theorem sortingRank_copies
    (he : ∀ p v ν i, e (ρ p v) ν i = spechtAction ν p (e v ν i))
    (lam : Nat.Partition n) :
    finrank (ColorField n) (LinearMap.range (partitionSortingMap lam (tau n)
      (fun i => ρ (generator n (tau n) i)))) =
      ∑ ν, m ν * finrank (ColorField n) (LinearMap.range
        (partitionSortingMap lam (tau n) (spechtOperators ν))) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : ∀ j : CopyIndex m, AddCommGroup (SpechtSpace j.1) := fun _ => inferInstance
  let _ : ∀ j : CopyIndex m, Module (ColorField n) (SpechtSpace j.1) := fun _ => inferInstance
  let _ : ∀ j : CopyIndex m, Module.Finite (ColorField n) (SpechtSpace j.1) :=
    fun j => finite_specht j.1
  have H := LinearEquiv.ofBijective _ (sortingComponentsMap_bijective
    (W := fun j : CopyIndex m => SpechtSpace j.1)
    (A := fun j : CopyIndex m => spechtOperators j.1) (U := fun i => ρ (generator n (tau n) i))
    (e := e.trans (flattenCopies m)) (flattenCopies_action (ρ := ρ) (e := e) he) (partitionRow lam)
    (partitionRow lam.conjugate) (tau n) (sortingSteps lam))
  rw [partitionSortingMap, H.finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro ν _
  change (∑ _ : Fin (m ν), finrank (ColorField n) (LinearMap.range
    (partitionSortingMap lam (tau n) (spechtOperators ν)))) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end LeanSF.QtKostka
