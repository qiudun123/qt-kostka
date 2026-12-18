module

public import SymmetricFunctions.VandermondeInterpolation
public import SymmetricFunctions.StaircaseEvaluation
public import SymmetricFunctions.AlternantShiftAction
public import SymmetricFunctions.ClearedDifferenceAction

/-! Actual finite difference operators at distinct field nodes, and their exact staircase-product intertwining. -/

@[expose] public section

namespace LeanSF.FiniteKernel

noncomputable def nodeDifferenceOperator (R S : Type*) [CommRing R] [Field S] [Algebra R S]
    (σ : Type*) [Fintype σ] [DecidableEq σ] (u : σ → S) (a b : R) :
    MvPolynomial σ R →ₗ[R] S :=
  (algebraMap R S b) ^ Fintype.card σ • (MvPolynomial.aeval u).toLinearMap +
    ∑ i : σ, ((1 - algebraMap R S b) * differenceWeight Finset.univ u (algebraMap R S b) i) •
      (MvPolynomial.aeval (Function.update u i (algebraMap R S a * u i))).toLinearMap

theorem nodeDifferenceOperator_apply (R S : Type*) [CommRing R] [Field S] [Algebra R S]
    (σ : Type*) [Fintype σ] [DecidableEq σ] (u : σ → S) (a b : R) (P : MvPolynomial σ R) :
    nodeDifferenceOperator R S σ u a b P =
      (algebraMap R S b) ^ Fintype.card σ * MvPolynomial.aeval u P +
      ∑ i : σ, ((1 - algebraMap R S b) * differenceWeight Finset.univ u (algebraMap R S b) i) *
        MvPolynomial.aeval (Function.update u i (algebraMap R S a * u i)) P := by
  simp only [nodeDifferenceOperator, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, AlgHom.toLinearMap_apply, smul_eq_mul]

theorem nodeDifferenceOperator_mul_staircase (R S : Type*) [CommRing R] [Field S] [Algebra R S]
    {N : ℕ} (u : Fin N → S) (hu : Function.Injective u) (a b : R) (hab : a * b = 1)
    (P : MvPolynomial (Fin N) R) :
    nodeDifferenceOperator R S (Fin N) u a b P *
        MvPolynomial.aeval u (SymmetricFunction.staircaseAlternant R N) =
      (algebraMap R S b) ^ N *
        MvPolynomial.aeval u (P * SymmetricFunction.staircaseAlternant R N) +
      (1 - algebraMap R S b) * (algebraMap R S b) ^ (N - 1) *
        MvPolynomial.aeval u (summedVariableRescale R (Fin N) a
          (P * SymmetricFunction.staircaseAlternant R N)) := by
  have habS : algebraMap R S a * algebraMap R S b = 1 := by
    simpa only [map_mul, map_one] using congrArg (algebraMap R S) hab
  have hw (i : Fin N) : differenceWeight Finset.univ u (algebraMap R S b) i *
      MvPolynomial.aeval u (SymmetricFunction.staircaseAlternant R N) =
      (algebraMap R S b) ^ (N - 1) *
        MvPolynomial.aeval (Function.update u i (algebraMap R S a * u i))
          (SymmetricFunction.staircaseAlternant R N) := by
    simpa only [SymmetricFunction.aeval_staircaseAlternant] using
      differenceWeight_mul_staircaseDet u hu i (algebraMap R S a) (algebraMap R S b) habS
  rw [nodeDifferenceOperator_apply, Fintype.card_fin, add_mul, Finset.sum_mul,
    summedVariableRescale_apply, map_sum]
  simp_rw [aeval_variableRescale, map_mul]
  rw [mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (1 - algebraMap R S b) *
        MvPolynomial.aeval (Function.update u i (algebraMap R S a * u i)) P *
        (differenceWeight Finset.univ u (algebraMap R S b) i *
          MvPolynomial.aeval u (SymmetricFunction.staircaseAlternant R N)) := by ring
    _ = _ := by rw [hw i]; ring

theorem nodeDifferenceOperator_eigen_of_product (R S : Type*) [CommRing R] [Field S] [Algebra R S]
    {N : ℕ} (u : Fin N → S) (hu : Function.Injective u) (a b : R) (hab : a * b = 1)
    (P : MvPolynomial (Fin N) R) (eigenvalue : R)
    (hP : summedVariableRescale R (Fin N) a (P * SymmetricFunction.staircaseAlternant R N) =
      eigenvalue • (P * SymmetricFunction.staircaseAlternant R N)) :
    nodeDifferenceOperator R S (Fin N) u a b P =
      ((algebraMap R S b) ^ N + (1 - algebraMap R S b) * (algebraMap R S b) ^ (N - 1) *
        algebraMap R S eigenvalue) * MvPolynomial.aeval u P := by
  apply mul_right_cancel₀ (SymmetricFunction.aeval_staircaseAlternant_ne_zero (R := R) u hu)
  rw [nodeDifferenceOperator_mul_staircase R S u hu a b hab, hP, map_smul, map_mul,
    Algebra.smul_def]
  ring

theorem aeval_clearedDifferenceAction_nodes (R S : Type*) [CommRing R] [Field S] [Algebra R S]
    (σ : Type*) [Fintype σ] [DecidableEq σ] (u : σ → S) (hu : Function.Injective u)
    (a b : R) (P : MvPolynomial σ R) :
    MvPolynomial.aeval u (clearedDifferenceAction R Finset.univ a b P) =
      commonDifferenceDenominator Finset.univ u * nodeDifferenceOperator R S σ u a b P := by
  simp only [clearedDifferenceAction, map_add, map_sum, map_mul, MvPolynomial.aeval_C,
    map_pow, map_sub, map_one, aeval_commonDifferenceDenominator, aeval_clearedDifferenceWeight,
    aeval_variableRescale, nodeDifferenceOperator_apply, Finset.card_univ]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [← commonDenominator_mul_differenceWeight Finset.univ u (algebraMap R S b)
      hu.injOn i (Finset.mem_univ i)]
    ring

end LeanSF.FiniteKernel
