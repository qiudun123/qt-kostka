module

public import Papers.QtKostka.SpechtSeed

/-!
# Identifying Specht modules with their tableau blocks

The two surjections from the regular module have the same kernel.
Their quotient isomorphism preserves all left actions and sends the
class of the row sum to the nonzero distinguished row vector.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- The row Specht module and the matching seminormal representation are equivalent. -/
noncomputable def spechtTableau (lam : Nat.Partition n) :
    SpechtSpace lam ≃ₗ[ColorField n] TableauSpace lam :=
  ((spechtClass lam).quotKerEquivOfSurjective (spechtClass_surjective lam)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (spechtClass_ker lam)).trans
      ((rowSeedMap lam).quotKerEquivOfSurjective (rowSeedMap_surjective lam)))

/-- Formula on the class of every left multiple of the distinguished row sum. -/
theorem spechtTableau_class (lam : Nat.Partition n) (p : Hecke n (tau n)) :
    spechtTableau lam (spechtClass lam p) = tableauAction lam p (rowSeed lam) := by
  rw [spechtTableau, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- The comparison intertwines every element, with precisely the partition of the row ideal. -/
theorem spechtTableau_action (lam : Nat.Partition n) (p : Hecke n (tau n))
    (v : SpechtSpace lam) :
    spechtTableau lam (spechtAction lam p v) = tableauAction lam p (spechtTableau lam v) := by
  obtain ⟨q,rfl⟩ := spechtClass_surjective lam v
  rw [spechtAction_apply, spechtTableau_class, spechtTableau_class, map_mul, Module.End.mul_apply]

/-- Intertwining in the other direction. -/
theorem spechtTableau_symm_action (lam : Nat.Partition n) (p : Hecke n (tau n))
    (v : TableauSpace lam) :
    (spechtTableau lam).symm (tableauAction lam p v) =
      spechtAction lam p ((spechtTableau lam).symm v) := by
  apply (spechtTableau lam).injective
  rw [spechtTableau_action, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Each row Specht module is simple over the given finite field. -/
theorem specht_simple (lam : Nat.Partition n) : HeckeSimple (spechtAction lam) := by
  let _ := (tableau_simple lam).1
  refine ⟨(spechtTableau lam).symm.injective.nontrivial,?_⟩
  intro v hv w
  have hn : spechtTableau lam v ≠ 0 :=
    fun he => hv ((spechtTableau lam).injective (he.trans (map_zero _).symm))
  obtain ⟨p,hp⟩ := (tableau_simple lam).2 _ hn (spechtTableau lam w)
  exact ⟨p,(spechtTableau lam).injective ((spechtTableau_action _ _ _).trans hp)⟩

/-- The dimension of the left Specht module is the number of standard tableaux. -/
theorem finrank_specht (lam : Nat.Partition n) :
    Module.finrank (ColorField n) (SpechtSpace lam) = Fintype.card (SYT lam) :=
  (spechtTableau lam).finrank_eq.trans (finrank_tableauSpace lam)

/-- Finite-dimensionality of the actual cyclic quotient. -/
theorem finite_specht (lam : Nat.Partition n) : Module.Finite (ColorField n) (SpechtSpace lam) :=
  Module.Finite.of_surjective (spechtTableau lam).symm.toLinearMap
    (spechtTableau lam).symm.surjective

end LeanSF.QtKostka
