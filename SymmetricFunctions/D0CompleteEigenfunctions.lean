module

public import SymmetricFunctions.D0Operator
public import SymmetricFunctions.ParameterComplete

/-! Unconditional all-degree D0 eigenfunction identities for the actual q- and t-divided completes. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def parameterCompleteEigenvalue (i : Fin 2) (n : ℕ) : RationalFunction :=
  parameter i.rev + (1 - parameter i.rev) * parameter i ^ n

theorem D0_parameterComplete (i : Fin 2) (n : ℕ) :
    D0 (parameterComplete i n) = parameterCompleteEigenvalue i n • parameterComplete i n := by
  classical
  let b := parameter i.rev
  let A : ℕ → Symmetric := fun r =>
    (-1 : RationalFunction) ^ r • (elementary RationalFunction r * parameterComplete i (n - r))
  have hs : D0 (parameterComplete i n) =
      (1 - b) • (∑ r ∈ Finset.range (n + 1), A r) + b • parameterComplete i n := by
    rw [D0_eq_D0Truncated (parameterComplete_isHomogeneous i n), D0Truncated_apply]
    calc
      (∑ r ∈ Finset.range (n + 1), (-1 : RationalFunction) ^ r • D0Term r (parameterComplete i n)) =
          ∑ r ∈ Finset.range (n + 1), ((1 - b) • A r + if r = 0 then b • parameterComplete i n else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hrn : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
        rw [D0Term_apply, starPerp_elementary_parameterComplete, ite_eq_left hrn]
        by_cases hr0 : r = 0
        · subst r
          simp only [A, pow_zero, elementary_zero, one_smul, Nat.sub_zero, one_mul, ite_true]
          rw [← add_smul, sub_add_cancel, one_smul]
        · rw [ite_eq_right hr0, ite_eq_right hr0]
          change (-1 : RationalFunction) ^ r •
              (elementary RationalFunction r * ((1 - b) • parameterComplete i (n - r))) =
            (1 - b) • ((-1 : RationalFunction) ^ r •
              (elementary RationalFunction r * parameterComplete i (n - r))) + 0
          rw [add_zero, mul_smul_comm, smul_comm]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.smul_sum]
        simp
  calc
    D0 (parameterComplete i n) = (1 - b) • (parameter i ^ n • parameterComplete i n) +
        b • parameterComplete i n := by
      rw [hs]
      change (1 - b) • (∑ r ∈ Finset.range (n + 1), (-1 : RationalFunction) ^ r •
        (elementary RationalFunction r * parameterComplete i (n - r))) + _ = _
      rw [parameterComplete_elementary_convolution]
    _ = ((1 - b) * parameter i ^ n + b) • parameterComplete i n := by
      rw [smul_smul, add_smul]
    _ = parameterCompleteEigenvalue i n • parameterComplete i n := by
      congr 1
      dsimp [parameterCompleteEigenvalue, b]
      ring

theorem D0_complete_divided_oneMinusQ (n : ℕ) :
    D0 (inverseOneMinusParameter 0 (complete RationalFunction n)) =
      (t + (1 - t) * q ^ n) • inverseOneMinusParameter 0 (complete RationalFunction n) :=
  D0_parameterComplete 0 n

theorem D0_complete_divided_oneMinusT (n : ℕ) :
    D0 (inverseOneMinusParameter 1 (complete RationalFunction n)) =
      (q + (1 - q) * t ^ n) • inverseOneMinusParameter 1 (complete RationalFunction n) :=
  D0_parameterComplete 1 n

noncomputable def parameterCompleteHomogeneous (i : Fin 2) (n : ℕ) : homogeneousSubmodule RationalFunction n :=
  ⟨parameterComplete i n, parameterComplete_isHomogeneous i n⟩

theorem D0Homogeneous_parameterComplete (i : Fin 2) (n : ℕ) :
    D0Homogeneous n (parameterCompleteHomogeneous i n) =
      parameterCompleteEigenvalue i n • parameterCompleteHomogeneous i n := by
  apply Subtype.ext
  rw [D0Homogeneous_eq_D0]
  exact D0_parameterComplete i n

theorem parameterCompleteHomogeneous_ne_zero (i : Fin 2) (n : ℕ) :
    parameterCompleteHomogeneous i n ≠ 0 := by
  intro h
  exact parameterComplete_ne_zero i n (congrArg Subtype.val h)

end LeanSF.CoefficientField
