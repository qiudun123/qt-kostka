module

public import Papers.QtKostka.CoordinateDual

/-!
# Coordinate description of the dual of a quotient

Let c embed V into the coordinate space and let p map V onto Y. Pairing
with admissible vectors G, modulo the common annihilator L, gives the
dual of Y. Both the bijection and its formula on representatives are
proved here, for use with the two different coordinate spaces.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace Module

variable {K X V Y : Type*} [Field K] [Fintype X] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y] {c : V →ₗ[K] (X → K)} {p : V →ₗ[K] Y}
  {G L : Submodule K (X → K)}

/-- Every functional on the quotient can be realized by a coordinate vector in G. -/
theorem descendCoordinates_surjective (hc : Function.Injective c) (hp : Function.Surjective p)
    (hG : G = orthogonal ((LinearMap.ker p).map c)) :
    Function.Surjective (descendCoordinates c hp hG) := by
  intro φ
  obtain ⟨g, hg⟩ := coordinateFunctional_surjective hc (p.dualMap φ)
  have hm : g ∈ G := by
    rw [hG, ← coordinateFunctional_descends, hg]
    exact ⟨φ, rfl⟩
  refine ⟨⟨g, hm⟩, LinearMap.dualMap_injective_of_surjective hp ?_⟩
  rw [descendCoordinates_pull]
  exact hg

/-- Two admissible vectors give the same functional exactly modulo L. -/
theorem descendCoordinates_eq_zero (hp : Function.Surjective p)
    (hG : G = orthogonal ((LinearMap.ker p).map c)) (hL : L = orthogonal (LinearMap.range c))
    (g : G) : descendCoordinates c hp hG g = 0 ↔ g.val ∈ L := by
  rw [hL, ← coordinateFunctional_eq_zero, ← descendCoordinates_pull c hp hG g]
  exact (map_eq_zero_iff p.dualMap (LinearMap.dualMap_injective_of_surjective hp)).symm

/-- The actual pairing map on classes. -/
noncomputable def quotientPairing (hp : Function.Surjective p)
    (hG : G = orthogonal ((LinearMap.ker p).map c)) (hL : L = orthogonal (LinearMap.range c)) :
    Layer G L →ₗ[K] Dual K Y :=
  (L.comap G.subtype).liftQ (descendCoordinates c hp hG) fun g hg =>
    (descendCoordinates_eq_zero hp hG hL g).mpr hg

/-- The kernel calculation gives injectivity on classes. -/
theorem quotientPairing_bijective (hc : Function.Injective c) (hp : Function.Surjective p)
    (hG : G = orthogonal ((LinearMap.ker p).map c)) (hL : L = orthogonal (LinearMap.range c)) :
    Function.Bijective (quotientPairing hp hG hL) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨g, rfl⟩ := layerProjection_surjective G L v
    exact (layerProjection_eq_zero g).mpr ((descendCoordinates_eq_zero hp hG hL g).mp hv)
  · intro φ
    obtain ⟨g, h⟩ := descendCoordinates_surjective hc hp hG φ
    exact ⟨layerProjection G L g, h⟩

/-- The coordinate quotient is linearly isomorphic to the full dual of Y. -/
noncomputable def quotientDualEquiv (hc : Function.Injective c) (hp : Function.Surjective p)
    (hG : G = orthogonal ((LinearMap.ker p).map c)) (hL : L = orthogonal (LinearMap.range c)) :
    Layer G L ≃ₗ[K] Dual K Y :=
  LinearEquiv.ofBijective _ (quotientPairing_bijective hc hp hG hL)

/-- Exact value on the classes represented by g and v. -/
theorem quotientDualEquiv_apply (hc : Function.Injective c) (hp : Function.Surjective p)
    (hG : G = orthogonal ((LinearMap.ker p).map c)) (hL : L = orthogonal (LinearMap.range c))
    (g : G) (v : V) :
    quotientDualEquiv hc hp hG hL (layerProjection G L g) (p v) = pairing K X (c v) g.val :=
  descendCoordinates_apply c hp hG g v

end LeanSF.QtKostka
