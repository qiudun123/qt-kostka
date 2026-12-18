module

public import Papers.QtKostka.TableauMultiplicity

/-!
# All simple representations

Simplicity is stated in the cyclic-vector form for unital actions.
Every nonzero vector in a tableau representation generates the whole
space. Conversely a nonzero corner of a simple module determines an
intertwining isomorphism from the corresponding tableau space.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}
    {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}

/-- A nonzero module in which each nonzero vector is cyclic. -/
def HeckeSimple (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V) : Prop :=
  Nontrivial V ∧ ∀ v : V, v ≠ 0 → ∀ w : V, ∃ p, ρ p v = w

/-- Simplicity of the tableau action over the given field. -/
theorem tableau_simple (lam : Nat.Partition n) : HeckeSimple (tableauAction lam) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : Nonempty (SYT lam) := syt_nonempty lam
  refine ⟨inferInstance,?_⟩
  intro v hv w
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
  change v x ≠ 0 at hx
  refine ⟨∑ y : SYT lam, (w y / v x) • tableauUnit y x,?_⟩
  rw [map_sum, LinearMap.sum_apply]
  refine Eq.trans ?_ (tableauDelta_sum w)
  exact Finset.sum_congr rfl fun y _ => by
    rw [map_smul, LinearMap.smul_apply, tableauUnit_vector, smul_smul, div_mul_cancel₀ _ hx]

/-- A nonzero intertwiner from a simple representation is injective. -/
theorem HeckeSimple.injective {W : Type*} [AddCommGroup W] [Module (ColorField n) W]
    {σ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) W}
    {f : V →ₗ[ColorField n] W} (h : HeckeSimple ρ) (hf : f ∈ heckeHom ρ σ)
    (hne : ∃ v, f v ≠ 0) : Function.Injective f := by
  obtain ⟨v,hv⟩ := hne
  intro x y he
  by_contra hn
  obtain ⟨p,hp⟩ := h.2 (x-y) (sub_ne_zero.mpr hn) v
  exact hv (by rw [← hp, mem_heckeHom.mp hf, map_sub, he, sub_self, map_zero])

/-- Every simple representation is equivalent to a tableau representation. -/
theorem HeckeSimple.classification (h : HeckeSimple ρ) :
    ∃ (lam : Nat.Partition n) (e : TableauSpace lam ≃ₗ[ColorField n] V),
      e.toLinearMap ∈ heckeHom (tableauAction lam) ρ := by
  let _ := h.1
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have hx : ∃ (lam : Nat.Partition n) (x : SYT lam), multiplicityEntry ρ x v ≠ 0 := by
    by_contra! he
    apply hv
    apply (multiplicityCoordinates ρ).injective
    rw [map_zero]
    exact funext fun lam => funext fun x => he lam x
  obtain ⟨lam,x,hx⟩ := hx
  let u := multiplicityEntry ρ x v
  let f := tableauFromVector u
  have hf := tableauFromVector_mem u
  have hu : f (tableauDelta (baseTableau lam)) = u.val := by
    rw [show f = tableauFromVector u from rfl, tableauFromVector_delta,
      multiplicityPut_apply, multiplicitySpace_fixed]
  have hn : f (tableauDelta (baseTableau lam)) ≠ 0 := by
    rw [hu]
    exact fun he => hx (Subtype.ext he)
  have hi := (tableau_simple lam).injective hf ⟨_,hn⟩
  have hs : Function.Surjective f := by
    intro w
    obtain ⟨p,hp⟩ := h.2 _ hn w
    exact ⟨tableauAction lam p (tableauDelta (baseTableau lam)),
      (mem_heckeHom.mp hf p _).trans hp⟩
  exact ⟨lam,LinearEquiv.ofBijective f ⟨hi,hs⟩,hf⟩

end LeanSF.QtKostka
