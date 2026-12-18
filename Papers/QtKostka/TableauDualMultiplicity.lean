module

public import Papers.QtKostka.TableauCovectors

/-!
# Multiplicities of induced modules

The two Hom spaces have equal dimension, since they identify with the
same corner and its linear dual. Frobenius reciprocity now computes
the multiplicities of the induced and permutation representations.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V} {k : ℕ} {α : Fin k → ℕ}

/-- Multiplicity computed using Hom in the incoming direction. -/
theorem finrank_tableauDualEvaluation [Module.Finite (ColorField n) V]
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (lam : Nat.Partition n) :
    Module.finrank (ColorField n) (heckeHom ρ (tableauAction lam)) = tableauMultiplicity ρ lam := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  rw [(tableauDualEvaluation ρ lam).finrank_eq]
  change Module.finrank (ColorField n)
    (multiplicitySpace ρ lam →ₗ[ColorField n] ColorField n) = _
  rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
  rfl

/-- Multiplicities in the original balanced tensor product. -/
theorem induced_tableauMultiplicity (lam : Nat.Partition n) (hα : IsWeakComposition n α) :
    tableauMultiplicity (inducedAction n α (tau n)) lam = kostkaCount lam α := by
  let _ := Module.Finite.of_basis (inducedBasis hα (tau n))
  rw [← finrank_tableauDualEvaluation, finrank_tableauHom lam hα]

/-- The same multiplicity in the model on words. -/
theorem word_tableauMultiplicity (lam : Nat.Partition n) (hα : IsWeakComposition n α) :
    tableauMultiplicity (wordAction n α (tau n)) lam = kostkaCount lam α := by
  let _ := Module.Finite.of_basis (wordBasis (ColorField n) n α)
  rw [← finrank_tableauDualEvaluation, (wordReciprocity hα (tableauAction lam)).finrank_eq,
    finrank_tableauInvariants lam hα]

/-- The actual module equipped with its full equivariant decomposition, for every content. -/
theorem induced_tableauCopies (hα : IsWeakComposition n α) :
    ∃ e : InducedModule n α (tau n) ≃ₗ[ColorField n] TableauCopies (fun lam => kostkaCount lam α),
      ∀ p v lam i, e (inducedAction n α (tau n) p v) lam i = tableauAction lam p (e v lam i) := by
  let _ := Module.Finite.of_basis (inducedBasis hα (tau n))
  have he : tableauMultiplicity (inducedAction n α (tau n)) =
      (fun lam : Nat.Partition n => kostkaCount lam α) :=
    funext fun lam => induced_tableauMultiplicity lam hα
  rw [← he]
  exact ⟨tableauDecomposition _,fun p v _ i => tableauDecomposition_action p v i⟩

end LeanSF.QtKostka
