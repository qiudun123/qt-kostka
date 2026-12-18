module

public import Papers.QtKostka.InvariantLift
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Hecke generators on a submodule and its quotient

Stability under the simple generators suffices for stability under the
whole presented algebra. The restricted and quotient maps again give
left representations, with the ordinary inclusion and quotient maps
as intertwining maps.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : Fin (n - 1) → Module.End R V} {P : Submodule R V} {t : R}

/-- Stability tested at the given family of simple generators. -/
def GeneratorStable (A : Fin (n - 1) → Module.End R V) (P : Submodule R V) : Prop :=
  ∀ i, ∀ v ∈ P, A i v ∈ P

/-- Generator stability is precisely the submodule condition for a representation. -/
theorem generatorStable_iff (ρ : TypeAHecke.Hecke n t →ₐ[R] Module.End R V)
    (P : Submodule R V) :
    GeneratorStable (fun i => ρ (TypeAHecke.generator n t i)) P ↔
      ∀ h, ∀ v ∈ P, ρ h v ∈ P := by
  constructor
  · intro hs h
    obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective R (TypeAHecke.definingPairs n t) h
    induction p using FreeAlgebra.induction with
    | grade0 r =>
      intro v hv
      rw [AlgHom.commutes, AlgHom.commutes]
      exact P.smul_mem r hv
    | grade1 i => exact hs i
    | mul a b ha hb =>
      intro v hv
      rw [map_mul, map_mul, Module.End.mul_apply]
      exact ha _ (hb _ hv)
    | add a b ha hb =>
      intro v hv
      rw [map_add, map_add, LinearMap.add_apply]
      exact P.add_mem (ha v hv) (hb v hv)
  · exact fun hs i => hs _

/-- Simple operators on the actual submodule. -/
def restrictedGenerators (h : GeneratorStable A P) (i : Fin (n - 1)) : Module.End R P :=
  (A i).restrict (h i)

/-- Simple operators on the vector-space quotient of a stable submodule. -/
noncomputable def quotientGenerators (h : GeneratorStable A P) (i : Fin (n - 1)) :
    Module.End R (V ⧸ P) :=
  P.mapQ P (A i) (fun v hv => h i v hv)

/-- Intertwining at the inclusion. -/
theorem restrictedGenerators_apply (h : GeneratorStable A P) (i : Fin (n - 1)) (v : P) :
    (restrictedGenerators h i v).val = A i v.val := rfl

/-- Intertwining at the quotient. -/
theorem quotientGenerators_apply (h : GeneratorStable A P) (i : Fin (n - 1)) (v : V) :
    quotientGenerators h i (P.mkQ v) = P.mkQ (A i v) := rfl

/-- A stable subspace inherits all three relations. -/
theorem restrictedGenerators_relations (ha : TypeAHecke.Relations n t A)
    (h : GeneratorStable A P) : TypeAHecke.Relations n t (restrictedGenerators h) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · apply LinearMap.ext
    intro v
    exact Subtype.ext (DFunLike.congr_fun (ha.1 i) v.val)
  · apply LinearMap.ext
    intro v
    exact Subtype.ext (DFunLike.congr_fun (ha.2.1 i j hij) v.val)
  · apply LinearMap.ext
    intro v
    exact Subtype.ext (DFunLike.congr_fun (ha.2.2 i j hij) v.val)

/-- A quotient by a stable subspace inherits all three relations. -/
theorem quotientGenerators_relations (ha : TypeAHecke.Relations n t A)
    (h : GeneratorStable A P) : TypeAHecke.Relations n t (quotientGenerators h) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := P.mkQ_surjective w
    have e : A i (A i v) = (t - 1) • A i v + t • v := DFunLike.congr_fun (ha.1 i) v
    change P.mkQ (A i (A i v)) = (t - 1) • P.mkQ (A i v) + t • P.mkQ v
    rw [e, map_add, map_smul, map_smul]
  · apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := P.mkQ_surjective w
    exact congrArg P.mkQ (DFunLike.congr_fun (ha.2.1 i j hij) v)
  · apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := P.mkQ_surjective w
    exact congrArg P.mkQ (DFunLike.congr_fun (ha.2.2 i j hij) v)

end LeanSF.QtKostka
