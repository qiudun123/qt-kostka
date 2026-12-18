module

public import Papers.QtKostka.TableauInvariants

/-!
# Dimensions of parabolic invariants of the tableau action

The explicit equivalence realizes the ordinary Kostka count for every
weak composition. Combining with Frobenius reciprocity gives the full
Hom dimension from the prescribed induced module.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- The internal equations for the algebra representation use the explicit tableau operators. -/
theorem mem_tableauInvariants {f : TableauSpace lam} :
    f ∈ moduleInvariants α (tau n) (tableauAction lam) ↔
      BlockFixed α (tau n) (tableauOperator lam) f := by
  rw [moduleInvariants, mem_fixedSpace]
  simp only [tableauAction_generator]

/-- Reading the standardizations gives a linear equivalence with all functions on SSYT. -/
noncomputable def tableauInvariants (lam : Nat.Partition n) (hα : IsWeakComposition n α) :
    moduleInvariants α (tau n) (tableauAction lam) ≃ₗ[ColorField n]
      (SSYT lam α → ColorField n) where
  toFun v := tableauEvaluate lam α v.val
  invFun f := ⟨tableauExpand lam hα f, mem_tableauInvariants.mpr (tableauExpand_fixed hα f)⟩
  left_inv v := Subtype.ext (tableauExpand_evaluate hα (mem_tableauInvariants.mp v.property))
  right_inv := tableauEvaluate_expand hα
  map_add' f g := map_add (tableauEvaluate lam α) f.val g.val
  map_smul' c f := map_smul (tableauEvaluate lam α) c f.val

/-- The dimension is the actual number of semistandard fillings, with no restriction on k. -/
theorem finrank_tableauInvariants (lam : Nat.Partition n) (hα : IsWeakComposition n α) :
    Module.finrank (ColorField n) (moduleInvariants α (tau n) (tableauAction lam)) =
      kostkaCount lam α := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact (tableauInvariants lam hα).finrank_eq.trans (Module.finrank_pi (ColorField n))

/-- Intertwiners out of the induced module are coordinatized by the same SSYT. -/
noncomputable def tableauHom (lam : Nat.Partition n) (hα : IsWeakComposition n α) :
    heckeHom (inducedAction n α (tau n)) (tableauAction lam) ≃ₗ[ColorField n]
      (SSYT lam α → ColorField n) :=
  (inducedEvaluation α (tableauAction lam)).trans (tableauInvariants lam hα)

/-- The dimensions of these Hom spaces, before using a decomposition theorem. -/
theorem finrank_tableauHom (lam : Nat.Partition n) (hα : IsWeakComposition n α) :
    Module.finrank (ColorField n) (heckeHom (inducedAction n α (tau n)) (tableauAction lam)) =
      kostkaCount lam α :=
  (inducedEvaluation α (tableauAction lam)).finrank_eq.trans (finrank_tableauInvariants lam hα)

end LeanSF.QtKostka
