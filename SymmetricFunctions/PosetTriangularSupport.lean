module

public import SymmetricFunctions.PosetTriangularEigenvectors

/-! Upper support is preserved and reflected by an actual finite poset-triangular matrix with unit diagonal; concrete basis-change flags and principal coordinates follow. -/

@[expose] public section

namespace LeanSF

open scoped Matrix

variable {ι R : Type*} [Fintype ι] [PartialOrder ι]

theorem posetTriangular_preserves_upper_support [Semiring R]
    (A : Matrix ι ι R) (hA : ∀ i j, A i j ≠ 0 → j ≤ i)
    (U : Set ι) (hU : ∀ i j, i ∈ U → i ≤ j → j ∈ U)
    (v : ι → R) (hv : ∀ i, v i ≠ 0 → i ∈ U) :
    ∀ i, (A *ᵥ v) i ≠ 0 → i ∈ U := by
  intro i hi
  by_contra hnot
  apply hi
  rw [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases haj : A i j = 0
  · rw [haj, zero_mul]
  · by_cases hvj : v j = 0
    · rw [hvj, mul_zero]
    · exact False.elim (hnot (hU j i (hv j hvj) (hA i j haj)))

theorem posetTriangular_reflects_upper_support [Semiring R]
    (A : Matrix ι ι R) (hA : ∀ i j, A i j ≠ 0 → j ≤ i)
    (hd : ∀ i, IsUnit (A i i)) (U : Set ι)
    (hU : ∀ i j, i ∈ U → i ≤ j → j ∈ U)
    (v : ι → R) (hv : ∀ i, (A *ᵥ v) i ≠ 0 → i ∈ U) :
    ∀ i, v i ≠ 0 → i ∈ U := by
  classical
  intro i hi
  by_contra hnot
  let s := Finset.univ.filter (fun j => v j ≠ 0 ∧ j ∉ U)
  obtain ⟨k, hk⟩ := s.exists_minimal ⟨i, by simp [s, hi, hnot]⟩
  have hk0 : v k ≠ 0 := (Finset.mem_filter.mp hk.1).2.1
  have hkU : k ∉ U := (Finset.mem_filter.mp hk.1).2.2
  have hrow : (A *ᵥ v) k = A k k * v k := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_single k ?_ (by simp)
    intro j _ hjk
    by_cases hvj : v j = 0
    · rw [hvj, mul_zero]
    · by_cases haj : A k j = 0
      · rw [haj, zero_mul]
      · have hjle := hA k j haj
        have hjU : j ∉ U := fun hj => hkU (hU j k hj hjle)
        have hkle := hk.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj, hjU⟩) hjle
        exact False.elim (hjk (le_antisymm hjle hkle))
  have hz : (A *ᵥ v) k = 0 := by
    by_contra hn
    exact hkU (hv k hn)
  have hp : A k k * v k = 0 := hrow.symm.trans hz
  obtain ⟨u, hu⟩ := hd k
  have hc := congrArg (fun r : R => (↑u⁻¹ : R) * r) hp
  have hunit : (↑u⁻¹ : R) * A k k = 1 := by
    rw [← hu]
    exact Units.inv_mul u
  rw [← mul_assoc, hunit, one_mul, mul_zero] at hc
  exact hk0 hc

theorem posetTriangular_principal_leading [Semiring R]
    (A : Matrix ι ι R) (hA : ∀ i j, A i j ≠ 0 → j ≤ i)
    (v : ι → R) (μ : ι) (hv : ∀ j, v j ≠ 0 → μ ≤ j) :
    (A *ᵥ v) μ = A μ μ * v μ := by
  classical
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_single μ ?_ (by simp)
  intro j _ hjμ
  by_cases haj : A μ j = 0
  · rw [haj, zero_mul]
  · by_cases hvj : v j = 0
    · rw [hvj, mul_zero]
    · exact False.elim (hjμ (le_antisymm (hA μ j haj) (hv j hvj)))

variable [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]

theorem basis_upper_support_iff (b c : Module.Basis ι R M)
    (hbc : ∀ i j, c.repr (b j) i ≠ 0 → j ≤ i)
    (hd : ∀ i, IsUnit (c.repr (b i) i)) (U : Set ι)
    (hU : ∀ i j, i ∈ U → i ≤ j → j ∈ U) (f : M) :
    (∀ i, b.repr f i ≠ 0 → i ∈ U) ↔ (∀ i, c.repr f i ≠ 0 → i ∈ U) := by
  classical
  let A : Matrix ι ι R := LinearMap.toMatrix b c LinearMap.id
  have hA : ∀ i j, A i j ≠ 0 → j ≤ i := by
    simpa only [A, LinearMap.toMatrix_apply, LinearMap.id_apply] using hbc
  have hdiag : ∀ i, IsUnit (A i i) := by
    simpa only [A, LinearMap.toMatrix_apply, LinearMap.id_apply] using hd
  have he : A *ᵥ (fun j => b.repr f j) = (fun j => c.repr f j) :=
    LinearMap.toMatrix_mulVec_repr b c LinearMap.id f
  constructor
  · intro hb
    have h := posetTriangular_preserves_upper_support A hA U hU _ hb
    simpa only [he] using h
  · intro hc
    apply posetTriangular_reflects_upper_support A hA hdiag U hU
    simpa only [he] using hc

theorem basis_principal_leading_eq (b c : Module.Basis ι R M)
    (hbc : ∀ i j, c.repr (b j) i ≠ 0 → j ≤ i)
    (hd : ∀ i, c.repr (b i) i = 1) (f : M) (μ : ι)
    (hf : ∀ j, b.repr f j ≠ 0 → μ ≤ j) : c.repr f μ = b.repr f μ := by
  classical
  let A : Matrix ι ι R := LinearMap.toMatrix b c LinearMap.id
  have hA : ∀ i j, A i j ≠ 0 → j ≤ i := by
    simpa only [A, LinearMap.toMatrix_apply, LinearMap.id_apply] using hbc
  have he : A *ᵥ (fun j => b.repr f j) = (fun j => c.repr f j) :=
    LinearMap.toMatrix_mulVec_repr b c LinearMap.id f
  have h := posetTriangular_principal_leading A hA _ μ hf
  simpa only [he, A, LinearMap.toMatrix_apply, LinearMap.id_apply, hd μ, one_mul] using h

end LeanSF
