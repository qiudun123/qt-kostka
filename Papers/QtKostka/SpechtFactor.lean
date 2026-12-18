module

public import Papers.QtKostka.SpechtDecomposition

/-!
# The multiplicity change at a Specht factor

A factor is given by a surjection from the next submodule, equivariant
on all its elements and with kernel the previous submodule.
Intersecting with a fixed diagonal idempotent computes its contribution
to the multiplicity of any shape.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke Module
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}
    {P Q : Submodule (ColorField n) V} {μ : Nat.Partition n}

/-- Stability for the whole representation, using the vector subspace convention. -/
def HeckeStable (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (P : Submodule (ColorField n) V) : Prop :=
  ∀ a, ∀ v ∈ P, ρ a v ∈ P

/-- One factor, specified by the actual quotient map to the row Specht module. -/
def SpechtFactor (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (P Q : Submodule (ColorField n) V) (μ : Nat.Partition n) : Prop :=
  P ≤ Q ∧ ∃ f : Q →ₗ[ColorField n] SpechtSpace μ, Function.Surjective f ∧
    (∀ v : Q, f v = 0 ↔ v.val ∈ P) ∧
    (∀ a (v : Q) (h : ρ a v.val ∈ Q), f ⟨ρ a v.val,h⟩ = spechtAction μ a (f v))

/-- The Specht factor is isomorphic to the literal vector-space subquotient.
Equivariance of the quotient map is part of the factor statement. -/
theorem SpechtFactor.quotient (h : SpechtFactor ρ P Q μ) :
    Nonempty ((Q ⧸ P.comap Q.subtype) ≃ₗ[ColorField n] SpechtSpace μ) := by
  obtain ⟨_, f, hs, hk, _⟩ := h
  have he : LinearMap.ker f = P.comap Q.subtype := by
    ext v
    exact LinearMap.mem_ker.trans (hk v)
  rw [← he]
  exact ⟨f.quotKerEquivOfSurjective hs⟩

/-- Exact increment for each diagonal idempotent along a filtration.
This computation makes no assumption about which filtration was used. -/
theorem SpechtFactor.corner [Module.Finite (ColorField n) V]
    (h : SpechtFactor ρ P Q μ) (hs : HeckeStable ρ Q) (lam : Nat.Partition n) :
    finrank (ColorField n) ↥(Q ⊓ multiplicitySpace ρ lam) =
      (if lam = μ then 1 else 0) + finrank (ColorField n) ↥(P ⊓ multiplicitySpace ρ lam) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  obtain ⟨hle,f,hf,hk,he⟩ := h
  let A := multiplicitySpace ρ lam
  let a := tableauUnit (baseTableau lam) (baseTableau lam)
  let g := f.comp (Submodule.inclusion (show Q ⊓ A ≤ Q from inf_le_left))
  let j := Submodule.inclusion (show P ⊓ A ≤ Q ⊓ A from inf_le_inf hle le_rfl)
  have hj : Function.Injective j := by
    intro v w hh
    have hh' := congrArg Subtype.val hh
    exact Subtype.ext hh'
  have hker : LinearMap.ker g = LinearMap.range j := by
    ext v
    rw [LinearMap.mem_ker,LinearMap.mem_range]
    change f ⟨v.val,v.property.1⟩ = 0 ↔ _
    rw [hk]
    constructor
    · intro hv
      exact ⟨⟨v.val,hv,v.property.2⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact u.property.1
  have hr : LinearMap.range g = multiplicitySpace (spechtAction μ) lam := by
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      refine ⟨g v,?_⟩
      have hh : ρ a v.val = v.val := multiplicitySpace_fixed (ρ := ρ) (lam := lam)
        ⟨v.val, v.property.2⟩
      change spechtAction μ a (f ⟨v.val,v.property.1⟩) = f ⟨v.val,v.property.1⟩
      rw [← he a _ (hs a _ v.property.1)]
      exact congrArg f (Subtype.ext hh)
    · rintro ⟨y,rfl⟩
      obtain ⟨v,rfl⟩ := hf y
      exact ⟨⟨ρ a v.val,hs a _ v.property,⟨v.val,rfl⟩⟩,he a v _⟩
  have ht := g.finrank_range_add_finrank_ker
  rw [hr,hker,LinearMap.finrank_range_of_inj hj] at ht
  have hcount := spechtMultiplicity_self μ lam
  rw [spechtMultiplicity_eq] at hcount
  rw [← hcount]
  exact ht.symm


end LeanSF.QtKostka
