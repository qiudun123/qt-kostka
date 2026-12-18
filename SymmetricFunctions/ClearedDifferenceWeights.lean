module

public import SymmetricFunctions.FiniteKernelPartialFractions

/-! A canonical common denominator over all ordered distinct pairs clears the actual finite difference weights, without an ordering of the alphabet. -/

@[expose] public section

namespace LeanSF.FiniteKernel

variable {A B ι : Type*} [CommRing A] [CommRing B] [DecidableEq ι]

noncomputable def differenceDenominator (s : Finset ι) (u : ι → A) (i : ι) : A :=
  ∏ j ∈ s.erase i, (u i - u j)

noncomputable def differenceNumerator (s : Finset ι) (u : ι → A) (b : A) (i : ι) : A :=
  ∏ j ∈ s.erase i, (u i - b * u j)

noncomputable def commonDifferenceDenominator (s : Finset ι) (u : ι → A) : A :=
  ∏ i ∈ s, differenceDenominator s u i

noncomputable def clearedDifferenceWeight (s : Finset ι) (u : ι → A) (b : A) (i : ι) : A :=
  differenceNumerator s u b i * ∏ j ∈ s.erase i, differenceDenominator s u j

theorem map_differenceDenominator (φ : A →+* B) (s : Finset ι) (u : ι → A) (i : ι) :
    φ (differenceDenominator s u i) = differenceDenominator s (fun j => φ (u j)) i := by
  simp only [differenceDenominator, map_prod, map_sub]

theorem map_differenceNumerator (φ : A →+* B) (s : Finset ι) (u : ι → A) (b : A) (i : ι) :
    φ (differenceNumerator s u b i) = differenceNumerator s (fun j => φ (u j)) (φ b) i := by
  simp only [differenceNumerator, map_prod, map_sub, map_mul]

theorem map_commonDifferenceDenominator (φ : A →+* B) (s : Finset ι) (u : ι → A) :
    φ (commonDifferenceDenominator s u) = commonDifferenceDenominator s (fun j => φ (u j)) := by
  simp only [commonDifferenceDenominator, map_prod, map_differenceDenominator]

theorem map_clearedDifferenceWeight (φ : A →+* B) (s : Finset ι) (u : ι → A) (b : A) (i : ι) :
    φ (clearedDifferenceWeight s u b i) = clearedDifferenceWeight s (fun j => φ (u j)) (φ b) i := by
  simp only [clearedDifferenceWeight, map_mul, map_prod, map_differenceNumerator, map_differenceDenominator]

theorem commonDifferenceDenominator_factor (s : Finset ι) (u : ι → A) (i : ι) (hi : i ∈ s) :
    commonDifferenceDenominator s u = differenceDenominator s u i *
      ∏ j ∈ s.erase i, differenceDenominator s u j :=
  (Finset.mul_prod_erase s (fun j => differenceDenominator s u j) hi).symm

theorem differenceDenominator_ne_zero {K : Type*} [CommRing K] [IsDomain K] (s : Finset ι) (u : ι → K)
    (hu : Set.InjOn u s) (i : ι) (hi : i ∈ s) : differenceDenominator s u i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1
    (hu (Finset.mem_erase.mp hj).2 hi h.symm))

theorem commonDifferenceDenominator_ne_zero {K : Type*} [CommRing K] [IsDomain K] (s : Finset ι) (u : ι → K)
    (hu : Set.InjOn u s) : commonDifferenceDenominator s u ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  exact fun i hi => differenceDenominator_ne_zero s u hu i hi

theorem differenceWeight_eq_div {K : Type*} [Field K] (s : Finset ι) (u : ι → K) (b : K) (i : ι) :
    differenceWeight s u b i = differenceNumerator s u b i / differenceDenominator s u i :=
  Finset.prod_div_distrib _ _

theorem commonDenominator_mul_differenceWeight {K : Type*} [Field K] (s : Finset ι) (u : ι → K)
    (b : K) (hu : Set.InjOn u s) (i : ι) (hi : i ∈ s) :
    commonDifferenceDenominator s u * differenceWeight s u b i = clearedDifferenceWeight s u b i := by
  have hd := differenceDenominator_ne_zero s u hu i hi
  rw [commonDifferenceDenominator_factor s u i hi, differenceWeight_eq_div, clearedDifferenceWeight]
  field_simp [hd]

end LeanSF.FiniteKernel
