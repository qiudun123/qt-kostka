module

public import Papers.QtKostka.SpechtDecomposition

/-!
# Fixed subspaces in a split module

Taking invariants componentwise in the finite direct sum gives a
linear equivalence. Counting its coordinates gives the integer
dimension formula for every composition, including zero parts.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}
    {k : ℕ} {α : Fin k → ℕ} [Module.Finite (ColorField n) V]

/-- An internal generator acts by the specified scalar exactly when it does
so in each copy in the decomposition. -/
theorem invariantCopies_iff (v : V) :
    v ∈ moduleInvariants α (tau n) ρ ↔
      ∀ lam i, tableauDecomposition ρ v lam i ∈
        moduleInvariants α (tau n) (tableauAction lam) := by
  simp only [mem_moduleInvariants_iff]
  constructor
  · intro h lam i a ha
    rw [← tableauDecomposition_action, h a ha, map_smul]
    rfl
  · intro h a ha
    apply (tableauDecomposition ρ).injective
    rw [map_smul]
    funext lam i
    rw [tableauDecomposition_action]
    exact h lam i a ha

/-- Taking invariants commutes with this direct sum, including empty blocks. -/
noncomputable def invariantCopies (α : Fin k → ℕ)
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) :
    moduleInvariants α (tau n) ρ ≃ₗ[ColorField n]
      ∀ lam, Fin (tableauMultiplicity ρ lam) →
        moduleInvariants α (tau n) (tableauAction lam) where
  toFun v lam i := ⟨tableauDecomposition ρ v.val lam i, (invariantCopies_iff _).mp v.property lam i⟩
  invFun w := ⟨(tableauDecomposition ρ).symm (fun lam i => (w lam i).val),
    (invariantCopies_iff _).mpr (by
      rw [LinearEquiv.apply_symm_apply]
      exact fun lam i => (w lam i).property)⟩
  left_inv v := Subtype.ext ((tableauDecomposition ρ).symm_apply_apply v.val)
  right_inv w := funext fun lam => funext fun i => Subtype.ext (congrFun (congrFun
    ((tableauDecomposition ρ).apply_symm_apply (fun μ j => (w μ j).val)) lam) i)
  map_add' v w := funext fun lam => funext fun i => Subtype.ext (congrFun (congrFun
    (map_add (tableauDecomposition ρ) v.val w.val) lam) i)
  map_smul' c v := funext fun lam => funext fun i => Subtype.ext (congrFun (congrFun
    (map_smul (tableauDecomposition ρ) c v.val) lam) i)

/-- Sum of the dimensions of the invariant summands, with Specht multiplicities. -/
theorem finrank_moduleInvariants
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (hα : IsWeakComposition n α) :
    Module.finrank (ColorField n) (moduleInvariants α (tau n) ρ) =
      ∑ lam, spechtMultiplicity ρ lam * kostkaCount lam α := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  rw [(invariantCopies α ρ).finrank_eq, Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro lam _
  rw [Module.finrank_pi_fintype]
  simp only [finrank_tableauInvariants lam hα, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, spechtMultiplicity_eq]

/-- The invariant dimension of a single Specht module. -/
theorem finrank_spechtInvariants (lam : Nat.Partition n) (hα : IsWeakComposition n α) :
    Module.finrank (ColorField n) (moduleInvariants α (tau n) (spechtAction lam)) =
      kostkaCount lam α := by
  let _ := finite_specht lam
  rw [finrank_moduleInvariants _ hα]
  simp [spechtMultiplicity_self]

end LeanSF.QtKostka
