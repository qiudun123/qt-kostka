module

public import Papers.QtKostka.FiberFiltration

/-!
# Hecke actions on filtration quotients

Two stable subspaces P and Q of the original representation determine
the quotient of P by P intersected with Q. This realizes the two graded
actions without choosing representatives or splitting the filtration.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {U : Fin (n - 1) → Module.End R V} {P Q : Submodule R V} {t : R}

/-- P modulo the restriction of Q to P, equal to P/Q whenever Q is contained in P. -/
abbrev Layer (P Q : Submodule R V) := ↥P ⧸ Q.comap P.subtype

/-- The original map sending a vector of P to its class. -/
noncomputable def layerProjection (P Q : Submodule R V) : P →ₗ[R] Layer P Q :=
  (Q.comap P.subtype).mkQ

/-- Exactly the vectors in the preceding space project to zero. -/
theorem layerProjection_eq_zero (v : P) : layerProjection P Q v = 0 ↔ v.val ∈ Q :=
  Submodule.Quotient.mk_eq_zero _

/-- Every class is reached. -/
theorem layerProjection_surjective (P Q : Submodule R V) :
    Function.Surjective (layerProjection P Q) := (Q.comap P.subtype).mkQ_surjective

/-- The induced action on the preceding space is still stable. -/
theorem layer_stable (hp : GeneratorStable U P) (hq : GeneratorStable U Q) :
    GeneratorStable (restrictedGenerators hp) (Q.comap P.subtype) :=
  fun i v hv => hq i v.val hv

/-- The generators on the successive quotient. -/
noncomputable def layerGenerators (hp : GeneratorStable U P) (hq : GeneratorStable U Q)
    (i : Fin (n-1)) : Module.End R (Layer P Q) :=
  quotientGenerators (layer_stable hp hq) i

/-- The action on classes of representatives. -/
theorem layerGenerators_apply (hp : GeneratorStable U P) (hq : GeneratorStable U Q)
    (i : Fin (n-1)) (v : P) :
    layerGenerators hp hq i (layerProjection P Q v) =
      layerProjection P Q (restrictedGenerators hp i v) := rfl

/-- All defining relations on the quotient. -/
theorem layerGenerators_relations (h : TypeAHecke.Relations n t U)
    (hp : GeneratorStable U P) (hq : GeneratorStable U Q) :
    TypeAHecke.Relations n t (layerGenerators hp hq) :=
  quotientGenerators_relations (restrictedGenerators_relations h hp) (layer_stable hp hq)

/-- The induced left representation of the Hecke algebra. -/
noncomputable def layerAction (h : TypeAHecke.Relations n t U)
    (hp : GeneratorStable U P) (hq : GeneratorStable U Q) :
    TypeAHecke.Hecke n t →ₐ[R] Module.End R (Layer P Q) :=
  TypeAHecke.lift (layerGenerators_relations h hp hq)

/-- The algebra representation agrees with the prescribed generator actions. -/
theorem layerAction_generator (h : TypeAHecke.Relations n t U)
    (hp : GeneratorStable U P) (hq : GeneratorStable U Q) (i : Fin (n-1)) :
    layerAction h hp hq (TypeAHecke.generator n t i) = layerGenerators hp hq i :=
  TypeAHecke.lift_generator _ _

/-- The graded module on the F side of formula (62). -/
abbrev FirstLayer (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) :=
  Layer (firstSpace μ d D) (firstSpace μ (d-1) D)

/-- The actual Hecke action on F at degree d modulo degree d-1. -/
noncomputable def firstLayerAction (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) :
    TypeAHecke.Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) (FirstLayer μ D d) :=
  layerAction (fiberOperator_relations μ D false) (firstSpace_stable μ D d)
    (firstSpace_stable μ D (d-1))

/-- The analogous quotient for G in the dual computation of Section 5. -/
abbrev LastLayer (μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ) :=
  Layer (lastSpace μ s D) (lastSpace μ (s-1) D)

/-- The opposite Hecke action on G modulo the preceding space. -/
noncomputable def lastLayerAction (μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ) :
    TypeAHecke.Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) (LastLayer μ D s) :=
  layerAction (fiberOperator_relations μ D true) (lastSpace_stable μ D s)
    (lastSpace_stable μ D (s-1))

end LeanSF.QtKostka
