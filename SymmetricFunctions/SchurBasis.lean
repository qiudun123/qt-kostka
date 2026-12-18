module

public import SymmetricFunctions.JacobiTrudiTriangular
public import SymmetricFunctions.WeightedTriangularBasis

/-! The Jacobi–Trudi Schur basis of each homogeneous component over every commutative ring. -/

@[expose] public section

open Module

namespace LeanSF.SymmetricFunction

noncomputable def schurBasis (R : Type*) [CommRing R] (n : ℕ) :
    Basis (Nat.Partition n) R (homogeneousSubmodule R n) := by
  classical
  letI : Fintype (Nat.Partition n) := Fintype.ofFinite _
  exact basisOfWeightedTriangular (completeBasis R n) (homogeneousSchur R) partitionSquare
    (fun μ ν h => completeBasis_repr_schur R μ ν h)

theorem schurBasis_apply (R : Type*) [CommRing R] (n : ℕ) (μ : Nat.Partition n) :
    schurBasis R n μ = homogeneousSchur R μ := by
  classical
  unfold schurBasis
  exact basisOfWeightedTriangular_apply (completeBasis R n) (homogeneousSchur R) partitionSquare
    (fun a b h => completeBasis_repr_schur R a b h) μ

theorem schurBasis_coe (R : Type*) [CommRing R] (n : ℕ) (μ : Nat.Partition n) :
    (schurBasis R n μ).val = schur R μ := by
  rw [schurBasis_apply]
  rfl

theorem schur_linearIndependent (R : Type*) [CommRing R] (n : ℕ) :
    LinearIndependent R (fun μ : Nat.Partition n => schur R μ) := by
  have h := (schurBasis R n).linearIndependent.map'
    (homogeneousSubmodule R n).subtype (Submodule.ker_subtype _)
  simpa only [Function.comp_def, Submodule.subtype_apply, schurBasis_coe] using h

theorem schur_span (R : Type*) [CommRing R] (n : ℕ) :
    Submodule.span R (Set.range (fun μ : Nat.Partition n => schur R μ)) =
      homogeneousSubmodule R n := by
  have h := congrArg (Submodule.map (homogeneousSubmodule R n).subtype) (schurBasis R n).span_eq
  simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def,
    Submodule.subtype_apply, schurBasis_coe, Submodule.map_top, Submodule.range_subtype] using h

end LeanSF.SymmetricFunction
