module

public import Papers.QtKostka.SpechtHom

/-!
# Equivariant decompositions into Specht modules

All products here have finite index sets, so they are the finite
direct sums with their coordinatewise operations. For induced
modules the copy indices run over exactly the Kostka multiplicities.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V} {k : ℕ} {α : Fin k → ℕ}

/-- The multiplicity matrix of the Specht modules themselves is the identity. -/
theorem spechtMultiplicity_self (μ lam : Nat.Partition n) :
    spechtMultiplicity (spechtAction μ) lam = if lam = μ then 1 else 0 := by
  let _ := finite_specht μ
  rw [spechtMultiplicity_eq, ← finrank_tableauDualEvaluation,
    (spechtHomEquiv (tableauAction lam) μ).finrank_eq, tableauHom_tableau]

/-- A direct sum with a specified finite number of copies of each actual Specht module. -/
abbrev SpechtCopies (m : Nat.Partition n → ℕ) :=
  ∀ lam : Nat.Partition n, Fin (m lam) → SpechtSpace lam

/-- Transport every summand at once to the original row realization. -/
noncomputable def toSpechtCopies (m : Nat.Partition n → ℕ) :
    TableauCopies m ≃ₗ[ColorField n] SpechtCopies m :=
  LinearEquiv.piCongrRight fun lam => LinearEquiv.piCongrRight fun _ => (spechtTableau lam).symm

/-- Decomposition with an explicit finite family of copies, counted by Hom. -/
theorem spechtDecomposition [Module.Finite (ColorField n) V]
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) :
    ∃ e : V ≃ₗ[ColorField n] SpechtCopies (spechtMultiplicity ρ),
      ∀ p v lam i, e (ρ p v) lam i = spechtAction lam p (e v lam i) := by
  have hd : spechtMultiplicity ρ = tableauMultiplicity ρ := funext (spechtMultiplicity_eq ρ)
  rw [hd]
  refine ⟨(tableauDecomposition ρ).trans (toSpechtCopies _),?_⟩
  intro p v lam i
  change (spechtTableau lam).symm (tableauDecomposition ρ (ρ p v) lam i) = _
  rw [tableauDecomposition_action, spechtTableau_symm_action]
  rfl

/-- Actual Specht multiplicity of a parabolically induced tensor module. -/
theorem induced_spechtMultiplicity (lam : Nat.Partition n) (hα : IsWeakComposition n α) :
    spechtMultiplicity (inducedAction n α (tau n)) lam = kostkaCount lam α :=
  (spechtMultiplicity_eq _ _).trans (induced_tableauMultiplicity lam hα)

/-- Equation (59), the full equivariant Young rule for every weak composition. -/
theorem youngRule (hα : IsWeakComposition n α) :
    ∃ e : InducedModule n α (tau n) ≃ₗ[ColorField n] SpechtCopies (fun lam => kostkaCount lam α),
      ∀ p v lam i, e (inducedAction n α (tau n) p v) lam i = spechtAction lam p (e v lam i) := by
  obtain ⟨e,he⟩ := induced_tableauCopies hα
  refine ⟨e.trans (toSpechtCopies _),?_⟩
  intro p v lam i
  change (spechtTableau lam).symm (e (inducedAction n α (tau n) p v) lam i) = _
  rw [he, spechtTableau_symm_action]
  rfl

end LeanSF.QtKostka
