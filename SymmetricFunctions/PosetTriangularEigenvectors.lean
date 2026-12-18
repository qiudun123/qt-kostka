module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Actual eigenvector support and uniqueness for finite partially ordered triangular matrices with separated diagonal entries. -/

@[expose] public section

namespace LeanSF

open scoped Matrix

variable {ι R : Type*} [Fintype ι] [PartialOrder ι]
  [CommRing R] [IsDomain R]

theorem posetTriangular_eigenvector_minimal_eq
    (A : Matrix ι ι R) (hA : ∀ i j, A i j ≠ 0 → j ≤ i)
    (hd : Function.Injective (fun i => A i i)) (v : ι → R) (μ : ι)
    (hv : A *ᵥ v = A μ μ • v) (k : ι) (hk : Minimal (fun j => v j ≠ 0) k) : k = μ := by
  classical
  have hrow : (A *ᵥ v) k = A k k * v k := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_single k ?_ (by simp)
    intro j _ hjk
    by_cases hvj : v j = 0
    · rw [hvj, mul_zero]
    · have haj : A k j = 0 := by
        by_contra hn
        have hjle := hA k j hn
        exact hjk (le_antisymm hjle (hk.2 hvj hjle))
      rw [haj, zero_mul]
  have he := congrFun hv k
  change (A *ᵥ v) k = A μ μ * v k at he
  rw [hrow] at he
  exact hd (mul_right_cancel₀ hk.1 he)

theorem posetTriangular_eigenvector_support
    (A : Matrix ι ι R) (hA : ∀ i j, A i j ≠ 0 → j ≤ i)
    (hd : Function.Injective (fun i => A i i)) (v : ι → R) (μ : ι)
    (hv : A *ᵥ v = A μ μ • v) (i : ι) (hi : v i ≠ 0) : μ ≤ i := by
  classical
  let s := Finset.univ.filter (fun j => v j ≠ 0 ∧ j ≤ i)
  obtain ⟨k, hk⟩ := s.exists_minimal ⟨i, by simp [s, hi]⟩
  have hk0 : v k ≠ 0 := (Finset.mem_filter.mp hk.1).2.1
  have hki : k ≤ i := (Finset.mem_filter.mp hk.1).2.2
  have hmin : Minimal (fun j => v j ≠ 0) k := by
    refine ⟨hk0, ?_⟩
    intro j hj hjk
    exact hk.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hjk.trans hki⟩) hjk
  have hkm := posetTriangular_eigenvector_minimal_eq A hA hd v μ hv k hmin
  simpa only [hkm] using hki

theorem posetTriangular_eigenvector_leading_ne_zero
    (A : Matrix ι ι R) (hA : ∀ i j, A i j ≠ 0 → j ≤ i)
    (hd : Function.Injective (fun i => A i i)) (v : ι → R) (μ : ι)
    (hv : A *ᵥ v = A μ μ • v) (hv0 : v ≠ 0) : v μ ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  let s := Finset.univ.filter (fun j => v j ≠ 0)
  obtain ⟨k, hk⟩ := s.exists_minimal ⟨i, by simpa [s] using hi⟩
  have hk0 : v k ≠ 0 := (Finset.mem_filter.mp hk.1).2
  have hmin : Minimal (fun j => v j ≠ 0) k := by
    refine ⟨hk0, ?_⟩
    intro j hj hjk
    exact hk.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hjk
  have hkm := posetTriangular_eigenvector_minimal_eq A hA hd v μ hv k hmin
  simpa only [hkm] using hk0

theorem posetTriangular_eigenvector_eq_of_leading
    (A : Matrix ι ι R) (hA : ∀ i j, A i j ≠ 0 → j ≤ i)
    (hd : Function.Injective (fun i => A i i)) (v w : ι → R) (μ : ι)
    (hv : A *ᵥ v = A μ μ • v) (hw : A *ᵥ w = A μ μ • w)
    (hc : v μ = w μ) : v = w := by
  by_contra hne
  have he : A *ᵥ (v - w) = A μ μ • (v - w) := by
    rw [Matrix.mulVec_sub, hv, hw, smul_sub]
  have hlead := posetTriangular_eigenvector_leading_ne_zero A hA hd (v - w) μ he
    (sub_ne_zero.mpr hne)
  exact hlead (sub_eq_zero.mpr hc)

end LeanSF
