module

public import SymmetricFunctions.PolynomialDifferenceWeights
public import SymmetricFunctions.WeightedTopComponent
public import SymmetricFunctions.RankWeights

/-! The actual highest weighted component of a cleared difference weight is a scalar power times that of the common denominator. -/

@[expose] public section

namespace LeanSF.FiniteKernel

open PolynomialWeight

def higherWeightCount {σ : Type*} [DecidableEq σ] (w : σ → ℕ) (s : Finset σ) (i : σ) : ℕ :=
  ((s.erase i).filter (fun j => w i < w j)).card

theorem weightedComponent_difference_factor (R : Type*) [CommRing R] {σ : Type*}
    (w : σ → ℕ) (i j : σ) (b : R) (hne : w i ≠ w j) :
    MvPolynomial.weightedHomogeneousComponent w (max (w i) (w j))
        (MvPolynomial.X i - MvPolynomial.C b * MvPolynomial.X j) =
      (if w i < w j then MvPolynomial.C b else 1) *
        MvPolynomial.weightedHomogeneousComponent w (max (w i) (w j))
          (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial σ R) := by
  simp only [map_sub, MvPolynomial.weightedHomogeneousComponent_C_mul, weightedComponent_X]
  by_cases h : w i < w j
  · simp [max_eq_right (Nat.le_of_lt h), hne, h]
  · have hji : w j < w i := by omega
    simp [max_eq_left (Nat.le_of_lt hji), Ne.symm hne, h]

theorem weightedComponent_differenceNumerator (R : Type*) [CommRing R] [IsDomain R]
    {σ : Type*} [DecidableEq σ] (w : σ → ℕ) (s : Finset σ) (i : σ) (b : R)
    (hw : ∀ j ∈ s.erase i, w i ≠ w j) :
    MvPolynomial.weightedHomogeneousComponent w (∑ j ∈ s.erase i, max (w i) (w j))
        (differenceNumerator s MvPolynomial.X (MvPolynomial.C b) i) =
      MvPolynomial.C (b ^ higherWeightCount w s i) *
        MvPolynomial.weightedHomogeneousComponent w (∑ j ∈ s.erase i, max (w i) (w j))
          (differenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R) i) := by
  rw [differenceNumerator, differenceDenominator,
    weightedComponent_prod_of_bounds R w _ _ _
      (fun j _ => weightedTotalDegree_X_sub_C_mul_X_le R w i j b),
    weightedComponent_prod_of_bounds R w _ _ _
      (fun j hj => (weightedTotalDegree_X_sub_X R w (Ne.symm (Finset.mem_erase.mp hj).1)).le)]
  have hc : (∏ j ∈ s.erase i, if w i < w j then MvPolynomial.C b else 1) =
      (MvPolynomial.C (b ^ higherWeightCount w s i) : MvPolynomial σ R) := by
    rw [← Finset.prod_filter, Finset.prod_const, ← map_pow]
    rfl
  rw [← hc, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  exact weightedComponent_difference_factor R w i j b (hw j hj)

theorem weightedComponent_clearedDifferenceWeight (R : Type*) [CommRing R] [IsDomain R]
    {σ : Type*} [DecidableEq σ] (w : σ → ℕ) (hw : Function.Injective w) (s : Finset σ)
    (i : σ) (hi : i ∈ s) (b : R) :
    MvPolynomial.weightedHomogeneousComponent w
        (MvPolynomial.weightedTotalDegree w
          (commonDifferenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R)))
          (clearedDifferenceWeight s MvPolynomial.X (MvPolynomial.C b) i) =
      MvPolynomial.C (b ^ higherWeightCount w s i) *
        MvPolynomial.weightedHomogeneousComponent w
          (MvPolynomial.weightedTotalDegree w
            (commonDifferenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R)))
              (commonDifferenceDenominator s MvPolynomial.X) := by
  let D : MvPolynomial σ R := differenceDenominator s MvPolynomial.X i
  let T : MvPolynomial σ R := ∏ j ∈ s.erase i, differenceDenominator s MvPolynomial.X j
  have hT : T ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j hj =>
    polynomial_differenceDenominator_ne_zero R s j (Finset.mem_erase.mp hj).2)
  have hc : MvPolynomial.weightedTotalDegree w
      (commonDifferenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R)) =
      MvPolynomial.weightedTotalDegree w D + MvPolynomial.weightedTotalDegree w T := by
    rw [commonDifferenceDenominator_factor s MvPolynomial.X i hi]
    exact weightedTotalDegree_mul R w (polynomial_differenceDenominator_ne_zero R s i hi) hT
  have hnum : MvPolynomial.weightedHomogeneousComponent w (MvPolynomial.weightedTotalDegree w D)
      (differenceNumerator s MvPolynomial.X (MvPolynomial.C b) i) =
      MvPolynomial.C (b ^ higherWeightCount w s i) *
        MvPolynomial.weightedHomogeneousComponent w (MvPolynomial.weightedTotalDegree w D) D := by
    change MvPolynomial.weightedHomogeneousComponent w
      (MvPolynomial.weightedTotalDegree w (differenceDenominator s MvPolynomial.X i)) _ = _
    rw [weightedDegree_differenceDenominator]
    exact weightedComponent_differenceNumerator R w s i b
      (fun j hj h => (Finset.mem_erase.mp hj).1 (hw h).symm)
  have hden : MvPolynomial.weightedHomogeneousComponent w
      (MvPolynomial.weightedTotalDegree w
        (commonDifferenceDenominator s (MvPolynomial.X : σ → MvPolynomial σ R)))
          (commonDifferenceDenominator s MvPolynomial.X) =
      MvPolynomial.weightedHomogeneousComponent w (MvPolynomial.weightedTotalDegree w D) D *
        MvPolynomial.weightedHomogeneousComponent w (MvPolynomial.weightedTotalDegree w T) T := by
    rw [hc, commonDifferenceDenominator_factor s MvPolynomial.X i hi]
    exact weightedComponent_mul_of_bounds R w D T _ _ le_rfl le_rfl
  rw [hden, hc, clearedDifferenceWeight,
    weightedComponent_mul_of_bounds R w _ T _ _
      (weightedDegree_differenceNumerator_le R w s b i) le_rfl, hnum]
  exact mul_assoc _ _ _

theorem rankWeight_injective (N : ℕ) : Function.Injective (rankWeight N) := by
  intro i j h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  rw [rankWeight_eq, rankWeight_eq] at h
  omega

theorem higherWeightCount_rankWeight {N : ℕ} (i : Fin N) :
    higherWeightCount (rankWeight N) Finset.univ i = i.val := by
  have hs : {j ∈ (Finset.univ : Finset (Fin N)).erase i | rankWeight N i < rankWeight N j} = Finset.Iio i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, rankWeight_lt_iff, Finset.mem_Iio]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨ne_of_lt h, h⟩
  rw [higherWeightCount, hs, Fin.card_Iio]

theorem rankComponent_clearedDifferenceWeight (R : Type*) [CommRing R] [IsDomain R]
    (N : ℕ) (i : Fin N) (b : R) :
    MvPolynomial.weightedHomogeneousComponent (rankWeight N)
        (MvPolynomial.weightedTotalDegree (rankWeight N)
          (commonDifferenceDenominator Finset.univ (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R)))
          (clearedDifferenceWeight Finset.univ MvPolynomial.X (MvPolynomial.C b) i) =
      MvPolynomial.C (b ^ i.val) *
        MvPolynomial.weightedHomogeneousComponent (rankWeight N)
          (MvPolynomial.weightedTotalDegree (rankWeight N)
            (commonDifferenceDenominator Finset.univ (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R)))
              (commonDifferenceDenominator Finset.univ MvPolynomial.X) := by
  simpa only [higherWeightCount_rankWeight] using weightedComponent_clearedDifferenceWeight R
    (rankWeight N) (rankWeight_injective N) Finset.univ i (Finset.mem_univ i) b

end LeanSF.FiniteKernel
