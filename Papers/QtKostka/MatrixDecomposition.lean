module

public import Papers.QtKostka.MultiplicityVectors

/-!
# The direct sum of the tableau representations

Now choose a finite basis of every multiplicity space and exchange
the order of the row and multiplicity indices. The resulting linear
equivalence is equivariant at every copy simultaneously.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}

/-- Dimension of the corner for a given partition. Its interpretation as the
number of copies in a direct sum is proved below. -/
noncomputable def tableauMultiplicity
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (lam : Nat.Partition n) : ℕ :=
  Module.finrank (ColorField n) (multiplicitySpace ρ lam)

/-- A finite direct sum of tableau spaces written as the associated finite product. -/
abbrev TableauCopies (m : Nat.Partition n → ℕ) :=
  ∀ lam : Nat.Partition n, Fin (m lam) → TableauSpace lam

variable [Module.Finite (ColorField n) V]

/-- A basis in each multiplicity space, indexed by its dimension. -/
noncomputable def multiplicityBasis
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (lam : Nat.Partition n) :
    Module.Basis (Fin (tableauMultiplicity ρ lam)) (ColorField n) (multiplicitySpace ρ lam) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact Module.finBasis (ColorField n) (multiplicitySpace ρ lam)

/-- Expand each row in the corresponding multiplicity basis. -/
noncomputable def multiplicityExpansion
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) :
    MultiplicityVectors ρ ≃ₗ[ColorField n] TableauCopies (tableauMultiplicity ρ) where
  toFun v lam i x := (multiplicityBasis ρ lam).equivFun (v lam x) i
  invFun w lam x := (multiplicityBasis ρ lam).equivFun.symm (fun i => w lam i x)
  left_inv v := funext fun lam => funext fun x =>
    (multiplicityBasis ρ lam).equivFun.symm_apply_apply (v lam x)
  right_inv w := funext fun lam => funext fun i => funext fun x =>
    congrFun ((multiplicityBasis ρ lam).equivFun.apply_symm_apply (fun j => w lam j x)) i
  map_add' v w := funext fun lam => funext fun i => funext fun x =>
    congrFun (map_add (multiplicityBasis ρ lam).equivFun (v lam x) (w lam x)) i
  map_smul' c v := funext fun lam => funext fun i => funext fun x =>
    congrFun (map_smul (multiplicityBasis ρ lam).equivFun c (v lam x)) i

/-- Decomposition of a finite-dimensional module into a finite sum of tableau copies. -/
noncomputable def tableauDecomposition
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) :
    V ≃ₗ[ColorField n] TableauCopies (tableauMultiplicity ρ) :=
  (multiplicityCoordinates ρ).trans (multiplicityExpansion ρ)

/-- The component of a vector in any of the chosen copies. -/
theorem tableauDecomposition_apply (v : V) (i : Fin (tableauMultiplicity ρ lam)) (x : SYT lam) :
    tableauDecomposition ρ v lam i x =
      (multiplicityBasis ρ lam).equivFun (multiplicityEntry ρ x v) i := rfl

/-- All Hecke actions are transported to the honest tableau actions on the copies. -/
theorem tableauDecomposition_action (p : Hecke n (tau n)) (v : V)
    (i : Fin (tableauMultiplicity ρ lam)) :
    tableauDecomposition ρ (ρ p v) lam i =
      tableauAction lam p (tableauDecomposition ρ v lam i) := by
  funext x
  rw [tableauDecomposition_apply, multiplicityEntry_action, ← tableauEntry_sum]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    tableauDecomposition_apply]

end LeanSF.QtKostka
