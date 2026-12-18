module

public import SymmetricFunctions.SchurBasis
public import SymmetricFunctions.JacobiTrudiDominance
public import SymmetricFunctions.PosetTriangularSupport

/-! Actual complete and Jacobi-Trudi Schur coordinates have the same principal dominance flags over every commutative ring, with matching leading coordinates. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem completeBasis_repr_schurBasis_dominance (R : Type*) [CommRing R] (n : ℕ)
    (μ ν : Nat.Partition n) (h : (completeBasis R n).repr (schurBasis R n μ) ν ≠ 0) :
    partitionDominanceLE μ ν := by
  rw [schurBasis_apply] at h
  exact completeBasis_repr_schur_dominance R μ ν h

@[simp] theorem completeBasis_repr_schurBasis_self (R : Type*) [CommRing R] (n : ℕ)
    (μ : Nat.Partition n) : (completeBasis R n).repr (schurBasis R n μ) μ = 1 := by
  rw [schurBasis_apply]
  simpa only [ite_true] using completeBasis_repr_schur R μ μ le_rfl

theorem schur_complete_support_iff (R : Type*) [CommRing R] (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule R n) :
    (∀ ν, (schurBasis R n).repr f ν ≠ 0 → partitionDominanceLE μ ν) ↔
      (∀ ν, (completeBasis R n).repr f ν ≠ 0 → partitionDominanceLE μ ν) := by
  let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
  exact basis_upper_support_iff (schurBasis R n) (completeBasis R n)
    (fun i j hij => completeBasis_repr_schurBasis_dominance R n j i hij)
    (fun i => by rw [completeBasis_repr_schurBasis_self]; exact isUnit_one)
    {ν | partitionDominanceLE μ ν}
    (fun i j hi hij => partitionDominanceLE_trans hi hij) f

theorem schur_support_of_complete_support (R : Type*) [CommRing R] (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule R n)
    (hf : ∀ ν, (completeBasis R n).repr f ν ≠ 0 → partitionDominanceLE μ ν) :
    ∀ ν, (schurBasis R n).repr f ν ≠ 0 → partitionDominanceLE μ ν :=
  (schur_complete_support_iff R n μ f).mpr hf

theorem complete_schur_leading_eq (R : Type*) [CommRing R] (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule R n)
    (hf : ∀ ν, (completeBasis R n).repr f ν ≠ 0 → partitionDominanceLE μ ν) :
    (completeBasis R n).repr f μ = (schurBasis R n).repr f μ := by
  let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
  exact basis_principal_leading_eq (schurBasis R n) (completeBasis R n)
    (fun i j hij => completeBasis_repr_schurBasis_dominance R n j i hij)
    (completeBasis_repr_schurBasis_self R n) f μ (schur_support_of_complete_support R n μ f hf)

theorem eq_sum_schur_dominating (R : Type*) [CommRing R] (n : ℕ) (μ : Nat.Partition n)
    (f : homogeneousSubmodule R n)
    (hf : ∀ ν, (schurBasis R n).repr f ν ≠ 0 → partitionDominanceLE μ ν) :
    f.val = ∑ ν : Nat.Partition n with partitionDominanceLE μ ν,
      (schurBasis R n).repr f ν • schur R ν := by
  classical
  have hs : f.val = ∑ ν : Nat.Partition n, (schurBasis R n).repr f ν • schur R ν := by
    have h := congrArg Subtype.val ((schurBasis R n).sum_repr f)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, schurBasis_coe] using h.symm
  rw [hs]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro ν _ hnot
  have hc : (schurBasis R n).repr f ν = 0 := by
    by_contra hn
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ν, hf ν hn⟩)
  rw [hc, zero_smul]

end LeanSF.SymmetricFunction
