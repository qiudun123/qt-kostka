module

public import Papers.QtKostka.GradedAction
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dual functionals in finite coordinates

Given an injection into a space of functions, every functional is given
by pairing with a coordinate vector. For a quotient, exactly the vectors
orthogonal to the image of the kernel descend to functionals on classes.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace Module

variable {K X V Y : Type*} [Field K] [Fintype X] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] {c : V →ₗ[K] (X → K)} {p : V →ₗ[K] Y}

/-- Pair a function with the coordinates of an input vector. -/
noncomputable def coordinateFunctional (c : V →ₗ[K] (X → K)) :
    (X → K) →ₗ[K] Dual K V :=
  c.dualMap.comp (pairing K X)

/-- Evaluation in the orientation with the input on the left. -/
theorem coordinateFunctional_apply (c : V →ₗ[K] (X → K)) (g : X → K) (v : V) :
    coordinateFunctional c g v = pairing K X (c v) g :=
  (pairing_isSymm K X).eq g (c v)

/-- The ambient dot product represents every functional on an embedded space. -/
theorem coordinateFunctional_surjective (hc : Function.Injective c) :
    Function.Surjective (coordinateFunctional c) := by
  intro φ
  obtain ⟨ψ, hψ⟩ := LinearMap.dualMap_surjective_of_injective hc φ
  obtain ⟨g, hg⟩ := (pairing K X).toDual (pairing_nondegenerate K X) |>.surjective ψ
  exact ⟨g, (congrArg c.dualMap hg).trans hψ⟩

/-- The kernel consists precisely of the vectors orthogonal to all coordinates. -/
theorem coordinateFunctional_eq_zero {g : X → K} :
    coordinateFunctional c g = 0 ↔ g ∈ orthogonal (LinearMap.range c) := by
  rw [mem_orthogonal]
  constructor
  · rintro h _ ⟨v, rfl⟩
    rw [← pairing_apply, ← coordinateFunctional_apply, h]
    rfl
  · intro h
    ext v
    rw [coordinateFunctional_apply]
    exact h _ ⟨v, rfl⟩

/-- A coordinate functional comes from the quotient exactly when it vanishes on the kernel. -/
theorem coordinateFunctional_descends (c : V →ₗ[K] (X → K)) (p : V →ₗ[K] Y) (g : X → K) :
    coordinateFunctional c g ∈ LinearMap.range p.dualMap ↔
      g ∈ orthogonal ((LinearMap.ker p).map c) := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator,
    mem_orthogonal]
  constructor
  · rintro h _ ⟨v, hv, rfl⟩
    exact (coordinateFunctional_apply c g v).symm.trans (h v hv)
  · intro h v hv
    rw [coordinateFunctional_apply]
    exact h _ (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)

variable {G : Submodule K (X → K)}

/-- Descend a coordinate functional to the given quotient using its injective pullback. -/
noncomputable def descendCoordinates (c : V →ₗ[K] (X → K)) (hp : Function.Surjective p)
    (hG : G = orthogonal ((LinearMap.ker p).map c)) : G →ₗ[K] Dual K Y :=
  (LinearEquiv.ofInjective p.dualMap (LinearMap.dualMap_injective_of_surjective hp)).symm.toLinearMap.comp
    (((coordinateFunctional c).comp G.subtype).codRestrict _ (fun g =>
      (coordinateFunctional_descends c p g.val).mpr (hG ▸ g.property)))

/-- Pulling back after descent recovers the original functional. -/
theorem descendCoordinates_pull (c : V →ₗ[K] (X → K)) (hp : Function.Surjective p)
    (hG : G = orthogonal ((LinearMap.ker p).map c)) (g : G) :
    p.dualMap (descendCoordinates c hp hG g) = coordinateFunctional c g.val := by
  let e := LinearEquiv.ofInjective p.dualMap (LinearMap.dualMap_injective_of_surjective hp)
  let ψ : LinearMap.range p.dualMap :=
    ⟨coordinateFunctional c g.val, (coordinateFunctional_descends c p g.val).mpr (hG ▸ g.property)⟩
  exact congrArg Subtype.val (e.apply_symm_apply ψ)

/-- On representatives, the descended functional still uses the given dot product. -/
theorem descendCoordinates_apply (c : V →ₗ[K] (X → K)) (hp : Function.Surjective p)
    (hG : G = orthogonal ((LinearMap.ker p).map c)) (g : G) (v : V) :
    descendCoordinates c hp hG g (p v) = pairing K X (c v) g.val := by
  rw [← LinearMap.dualMap_apply, descendCoordinates_pull, coordinateFunctional_apply]

end LeanSF.QtKostka
