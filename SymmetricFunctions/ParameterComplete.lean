module

public import SymmetricFunctions.ParameterAlphabet
public import SymmetricFunctions.DifferenceAlphabet
public import SymmetricFunctions.PerpComplete
public import SymmetricFunctions.AddMAlphabet

/-! Actual complete functions divided by (1-q) or (1-t), their adjoints and exact convolutions. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem oneMinusParameter_eq_differenceAlphabet (i : Fin 2) :
    (oneMinusParameter i).toAlgHom = differenceAlphabet RationalFunction (parameter i) := by
  apply power_algHom_ext
  intro j
  rw [AlgEquiv.coe_toAlgHom, oneMinusParameter_powerSum, differenceAlphabet_powerSum]

theorem oneAlphabet_oneMinusParameter_complete (i : Fin 2) (n : ℕ) :
    oneAlphabet RationalFunction (oneMinusParameter i (complete RationalFunction n)) =
      if n = 0 then 1 else 1 - parameter i := by
  change oneAlphabet RationalFunction ((oneMinusParameter i).toAlgHom (complete RationalFunction n)) = _
  rw [oneMinusParameter_eq_differenceAlphabet]
  cases n with
  | zero => simp only [complete_zero, map_one, ite_true]
  | succ n =>
    rw [oneAlphabet_difference_complete_succ, ite_eq_right (Nat.succ_ne_zero n)]

theorem oneMinusParameter_commute (i j : Fin 2) (f : Symmetric) :
    oneMinusParameter i (oneMinusParameter j f) = oneMinusParameter j (oneMinusParameter i f) := by
  have he : (oneMinusParameter i).toAlgHom.comp (oneMinusParameter j).toAlgHom =
      (oneMinusParameter j).toAlgHom.comp (oneMinusParameter i).toAlgHom := by
    apply power_algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, oneMinusParameter_powerSum,
      map_smul, smul_smul, mul_comm]
  exact DFunLike.congr_fun he f

theorem multiplyM_eq_parameter_complement (i : Fin 2) (f : Symmetric) :
    multiplyM f = oneMinusParameter i (oneMinusParameter i.rev f) := by
  fin_cases i
  · change multiplyM f = oneMinusParameter 0 (oneMinusParameter 1 f)
    exact multiplyM_eq_oneMinusParameters f
  · change multiplyM f = oneMinusParameter 1 (oneMinusParameter 0 f)
    rw [multiplyM_eq_oneMinusParameters, oneMinusParameter_commute]

theorem perp_oneMinusParameter_inverse (i : Fin 2) (f g : Symmetric) :
    perp RationalFunction (oneMinusParameter i f) (inverseOneMinusParameter i g) =
      inverseOneMinusParameter i (perp RationalFunction f g) := by
  change perp RationalFunction (powerScaleEquiv RationalFunction (oneMinusParameterUnit i) f)
    ((powerScaleEquiv RationalFunction (oneMinusParameterUnit i)).symm g) =
      (powerScaleEquiv RationalFunction (oneMinusParameterUnit i)).symm (perp RationalFunction f g)
  rw [powerScaleEquiv_perp, AlgEquiv.apply_symm_apply]

noncomputable def parameterComplete (i : Fin 2) (n : ℕ) : Symmetric :=
  inverseOneMinusParameter i (complete RationalFunction n)

@[simp] theorem parameterComplete_zero (i : Fin 2) : parameterComplete i 0 = 1 := by
  rw [parameterComplete, complete_zero, map_one]

theorem parameterComplete_isHomogeneous (i : Fin 2) (n : ℕ) : IsHomogeneous (parameterComplete i n) n :=
  inverseOneMinusParameter_isHomogeneous i (complete_isHomogeneous RationalFunction n)

theorem parameterComplete_ne_zero (i : Fin 2) (n : ℕ) : parameterComplete i n ≠ 0 := by
  intro h
  have hz := congrArg (oneMinusParameter i) h
  change oneMinusParameter i ((oneMinusParameter i).symm (complete RationalFunction n)) =
    oneMinusParameter i 0 at hz
  rw [AlgEquiv.apply_symm_apply, map_zero] at hz
  have ho := congrArg (oneAlphabet RationalFunction) hz
  rw [oneAlphabet_complete, map_zero] at ho
  exact one_ne_zero ho

theorem starPerp_elementary_parameterComplete (i : Fin 2) (r n : ℕ) :
    starPerp (elementary RationalFunction r) (parameterComplete i n) =
      if r ≤ n then (if r = 0 then 1 else 1 - parameter i.rev) • parameterComplete i (n - r) else 0 := by
  rw [starPerp_apply, starScale_elementary, multiplyM_eq_parameter_complement i]
  change perp RationalFunction (oneMinusParameter i (oneMinusParameter i.rev (complete RationalFunction r)))
    (inverseOneMinusParameter i (complete RationalFunction n)) = _
  rw [perp_oneMinusParameter_inverse, perp_homogeneous_complete RationalFunction
    (oneMinusParameter_isHomogeneous i.rev (complete_isHomogeneous RationalFunction r)),
    oneAlphabet_oneMinusParameter_complete]
  by_cases hr : r ≤ n
  · rw [ite_eq_left hr, ite_eq_left hr, map_smul]
    rfl
  · rw [ite_eq_right hr, ite_eq_right hr, map_zero]

theorem degreeScale_inverseOneMinusParameter_eq_sum (i : Fin 2) :
    (degreeScale RationalFunction (parameter i)).comp (inverseOneMinusParameter i).toAlgHom =
      powerEvaluationSum RationalFunction Symmetric (inverseOneMinusParameter i).toAlgHom
        (negativeAlphabet RationalFunction) := by
  apply power_algHom_ext
  intro j
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, inverseOneMinusParameter_powerSum,
    map_smul, degreeScale_powerSum, powerEvaluationSum_powerSum, negativeAlphabet_powerSum]
  rw [smul_smul, ← add_smul]
  congr 1
  have hd := one_sub_parameter_pow_ne_zero i j j.property
  field_simp [hd]
  ring

theorem parameterComplete_elementary_convolution (i : Fin 2) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), (-1 : RationalFunction) ^ r •
      (elementary RationalFunction r * parameterComplete i (n - r))) =
      parameter i ^ n • parameterComplete i n := by
  have h := complete_powerEvaluationSum RationalFunction Symmetric
    (inverseOneMinusParameter i).toAlgHom (negativeAlphabet RationalFunction) n
  rw [← degreeScale_inverseOneMinusParameter_eq_sum] at h
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, negativeAlphabet_complete] at h
  rw [degreeScale_of_isHomogeneous RationalFunction (parameter i)
    (inverseOneMinusParameter_isHomogeneous i (complete_isHomogeneous RationalFunction n))] at h
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun a : ℕ × ℕ =>
    inverseOneMinusParameter i (complete RationalFunction a.1) *
      ((-1 : RationalFunction) ^ a.2 • elementary RationalFunction a.2)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  change parameter i ^ n • inverseOneMinusParameter i (complete RationalFunction n) =
    ∑ r ∈ Finset.range (n + 1), inverseOneMinusParameter i (complete RationalFunction (n - r)) *
      ((-1 : RationalFunction) ^ r • elementary RationalFunction r) at h
  have ht (r : ℕ) : inverseOneMinusParameter i (complete RationalFunction (n - r)) *
      ((-1 : RationalFunction) ^ r • elementary RationalFunction r) =
      (-1 : RationalFunction) ^ r • (elementary RationalFunction r * parameterComplete i (n - r)) := by
    rw [mul_smul_comm, mul_comm]
    rfl
  simpa only [ht, parameterComplete] using h.symm

end LeanSF.CoefficientField
