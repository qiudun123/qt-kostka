module

public import SymmetricFunctions.ParameterVertex
public import SymmetricFunctions.ModifiedMacdonaldRows
public import SymmetricFunctions.AddOneComplete

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem addOneMinusParameter_inverse (i : Fin 2) (f : Symmetric) :
    addOneMinusParameterAlphabet i (inverseOneMinusParameter i f) =
      Polynomial.map (inverseOneMinusParameter i).toAlgHom.toRingHom
        (addOneAlphabet RationalFunction f) := by
  have he : (addOneMinusParameterAlphabet i).comp (inverseOneMinusParameter i).toAlgHom =
      (Polynomial.mapAlgHom (inverseOneMinusParameter i).toAlgHom).comp
        (addOneAlphabet RationalFunction) := by
    apply power_algHom_ext
    intro k
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      inverseOneMinusParameter_powerSum, map_smul, addOneMinusParameterAlphabet_powerSum,
      addOneAlphabet_powerSum, Polynomial.coe_mapAlgHom, map_add, map_pow,
      Polynomial.map_X, Polynomial.map_C,
      smul_add, smul_smul, inv_mul_cancel₀ (one_sub_parameter_pow_ne_zero i k k.property),
      one_smul, Polynomial.smul_C]
    with_unfolding_all
      change Polynomial.C ((1 - parameter i ^ (k : ℕ))⁻¹ • powerSum RationalFunction k) + _ =
        Polynomial.C (inverseOneMinusParameter i (powerSum RationalFunction k)) + _
      rw [inverseOneMinusParameter_powerSum]
  exact DFunLike.congr_fun he f

theorem coeff_addOneMinusParameter_parameterComplete (i : Fin 2) (n r : ℕ) :
    (addOneMinusParameterAlphabet i (parameterComplete i n)).coeff r =
      if r ≤ n then parameterComplete i (n - r) else 0 := by
  rw [parameterComplete, addOneMinusParameter_inverse, Polynomial.coeff_map,
    coeff_addOneAlphabet_complete]
  split_ifs
  · with_unfolding_all rfl
  · exact map_zero _

theorem parameterD_one_parameterComplete (i : Fin 2) (n : ℕ) :
    parameterD i 1 (parameterComplete i n) =
      (parameter i ^ (n + 1) - 1) • parameterComplete i (n + 1) := by
  have hs : parameterD i 1 (parameterComplete i n) =
      ∑ r ∈ Finset.range (n + 1), (-1 : RationalFunction) ^ (r + 1) •
        (elementary RationalFunction (r + 1) * parameterComplete i (n - r)) := by
    rw [parameterD, vertexOperator_eq_sum_range RationalFunction (oneMinusParameterUnit i) 1
      (parameterComplete_isHomogeneous i n)]
    apply Finset.sum_congr rfl
    intro r hr
    change signedElementaryInt RationalFunction (1 + (r : ℤ)) *
      (addOneMinusParameterAlphabet i (parameterComplete i n)).coeff r = _
    rw [coeff_addOneMinusParameter_parameterComplete,
      ite_eq_left (by have h := Finset.mem_range.mp hr; omega)]
    have hi : (1 : ℤ) + r = ((r + 1 : ℕ) : ℤ) := by omega
    rw [hi, signedElementaryInt_natCast, smul_mul_assoc]
  rw [hs]
  have h := parameterComplete_elementary_convolution i (n + 1)
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.add_sub_add_right, pow_zero, elementary_zero, one_mul, one_smul,
    Nat.sub_zero] at h
  rw [sub_smul, one_smul]
  exact eq_sub_of_add_eq h

theorem parameterD_one_row (n : ℕ) :
    parameterD 0 1 (modifiedMacdonald (Nat.Partition.indiscrete n)) =
      -modifiedMacdonald (Nat.Partition.indiscrete (n + 1)) := by
  rw [modifiedMacdonald_indiscrete, map_smul, parameterD_one_parameterComplete,
    modifiedMacdonald_indiscrete, smul_smul]
  simp only [geometricCompleteDenominator]
  rw [Finset.prod_range_succ]
  change (_ * (q ^ (n + 1) - 1)) • _ = -((_ * (1 - q ^ (n + 1))) • _)
  rw [← neg_smul]
  congr 1
  ring


end LeanSF.CoefficientField
