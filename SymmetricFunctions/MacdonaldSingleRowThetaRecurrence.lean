module

public import SymmetricFunctions.ParameterVertexRows
public import SymmetricFunctions.ParameterCompleteAddition
public import SymmetricFunctions.MacdonaldDProduct
public import SymmetricFunctions.ModifiedMacdonaldPiIntertwining
public import SymmetricFunctions.ThetaSeries
public import SymmetricFunctions.OmegaHall
public import SymmetricFunctions.DyckThetaModes
public import SymmetricFunctions.DyckSeedFirstOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Actual elementary divided-alphabet D0 commutators and single-row modes
needed for the direct row-Theta recurrence. No E-H identity is assumed. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem addOneAlphabet_elementary_succ (n : ℕ) :
    addOneAlphabet RationalFunction (elementary RationalFunction (n+1)) =
      Polynomial.C (elementary RationalFunction (n+1)) +
        Polynomial.X * Polynomial.C (elementary RationalFunction n) := by
  apply Polynomial.ext
  intro r
  rw [← perp_complete_eq_addOneCoefficient]
  have ho := omega_perp RationalFunction
    (elementary RationalFunction r) (complete RationalFunction (n+1))
  rw [omega_elementary, omega_complete] at ho
  rw [← ho, perp_homogeneous_complete RationalFunction
    (elementary_isHomogeneous RationalFunction r)]
  cases r with
  | zero =>
      simp [elementary_zero, map_one]
  | succ r =>
      cases r with
      | zero =>
          rw [oneAlphabet_elementary_one]
          simp [omega_complete]
      | succ r =>
          rw [oneAlphabet_elementary_eq_zero RationalFunction (r+1+1) (by omega)]
          simp only [zero_smul, ite_self, map_zero, Polynomial.coeff_add,
            Polynomial.coeff_C, Nat.succ_ne_zero, ite_false, Polynomial.coeff_X_mul]
          simp

theorem addM_divideM_elementary_succ (n : ℕ) :
    addMAlphabet (divideM (elementary RationalFunction (n+1))) =
      Polynomial.C (divideM (elementary RationalFunction (n+1))) +
        Polynomial.X * Polynomial.C (divideM (elementary RationalFunction n)) := by
  rw [addMAlphabet_apply, multiplyM_divideM, addOneAlphabet_elementary_succ]
  simp only [Polynomial.coe_mapAlgHom, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, AlgHom.coe_toRingHom, AlgEquiv.coe_toAlgHom]

theorem D0_mul_divideM_elementary_succ (n : ℕ) (f : Symmetric) :
    D0 (divideM (elementary RationalFunction (n+1))*f) -
      divideM (elementary RationalFunction (n+1))*D0 f =
      divideM (elementary RationalFunction n)*macdonaldD 1 f := by
  change macdonaldD 0 (divideM (elementary RationalFunction (n+1))*f) - _ = _
  rw [macdonaldD_mul, addM_divideM_elementary_succ, map_add,
    polynomialCoefficientContract_C]
  have hx : polynomialCoefficientContract RationalFunction Symmetric
      (fun r => macdonaldD (0+r) f)
      (Polynomial.X * Polynomial.C (divideM (elementary RationalFunction n))) =
      macdonaldD 1 f * divideM (elementary RationalFunction n) := by
    rw [mul_comm Polynomial.X, ← pow_one (Polynomial.X : Polynomial Symmetric),
      polynomialCoefficientContract_mul_X_pow, polynomialCoefficientContract_C]
    simp only [Nat.cast_one, zero_add]
  rw [hx]
  change D0 f*divideM (elementary RationalFunction (n+1)) +
    macdonaldD 1 f*divideM (elementary RationalFunction n) -
      divideM (elementary RationalFunction (n+1))*D0 f = _
  ring

theorem D0_macdonaldPi (f : Symmetric) :
    D0 (macdonaldPi f) = macdonaldPi (D0 f) := by
  have hc : Commute D0 macdonaldPi.toLinearMap := by
    rw [D0_eq_modifiedMacdonaldSpectral, macdonaldPi_eq_spectral]
    exact modifiedMacdonaldSpectral_commute _ _
  exact DFunLike.congr_fun hc.eq f

theorem D0_macdonaldPi_symm (f : Symmetric) :
    D0 (macdonaldPi.symm f) = macdonaldPi.symm (D0 f) := by
  have h := congrArg macdonaldPi.symm (D0_macdonaldPi (macdonaldPi.symm f))
  simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using h.symm

theorem partitionPi_indiscrete_succ (j : ℕ) (hj : 0 < j) :
    partitionPi (Nat.Partition.indiscrete (j+1)) =
      (1-q^j)*partitionPi (Nat.Partition.indiscrete j) := by
  have hle : YoungDiagram.ofPartition (Nat.Partition.indiscrete j) ≤
      YoungDiagram.ofPartition (Nat.Partition.indiscrete (j+1)) := by
    rw [partitionDiagram_indiscrete, partitionDiagram_indiscrete]
    intro c hc
    simp only [mem_rectangleDiagram] at hc ⊢
    exact ⟨hc.1, by omega⟩
  rw [partitionPi_oneBox hj _ _ hle]
  congr 1
  rw [partitionB, partitionB, partitionDiagram_indiscrete,
    partitionDiagram_indiscrete, diagramB_rectangle, diagramB_rectangle]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, mul_one]
  ring

theorem macdonaldPi_D1_symm_row (j : ℕ) (hj : 0 < j) :
    macdonaldPi (macdonaldD 1
      (macdonaldPi.symm (modifiedMacdonald (Nat.Partition.indiscrete j)))) =
      -t • (elementary RationalFunction 1 *
        modifiedMacdonald (Nat.Partition.indiscrete j) +
        macdonaldD 1 (modifiedMacdonald (Nat.Partition.indiscrete j))) -
      ((1-t)*(1-q^j)) • modifiedMacdonald (Nat.Partition.indiscrete (j+1)) := by
  let p := partitionPi (Nat.Partition.indiscrete j)
  have hp : p ≠ 0 := partitionPi_ne_zero _
  have hrow : macdonaldD 1 (modifiedMacdonald (Nat.Partition.indiscrete j)) =
      -t • (elementary RationalFunction 1 *
        modifiedMacdonald (Nat.Partition.indiscrete j)) -
        (1-t) • modifiedMacdonald (Nat.Partition.indiscrete (j+1)) := by
    simpa only [neg_smul] using macdonaldD_one_row j
  have he : macdonaldPi (elementary RationalFunction 1 *
      modifiedMacdonald (Nat.Partition.indiscrete j)) =
      p • (elementary RationalFunction 1 *
        modifiedMacdonald (Nat.Partition.indiscrete j) +
        macdonaldD 1 (modifiedMacdonald (Nat.Partition.indiscrete j))) := by
    rw [macdonaldPi_elementary_one_intertwining _
      (zeroAlphabet_of_isHomogeneous_pos RationalFunction
        (modifiedMacdonald_isHomogeneous _) hj), macdonaldPi_modifiedMacdonald,
      map_smul, mul_smul_comm, ← smul_add]
  calc
    _ = p⁻¹ • macdonaldPi
        (macdonaldD 1 (modifiedMacdonald (Nat.Partition.indiscrete j))) := by
      rw [macdonaldPi_symm_modifiedMacdonald, map_smul, map_smul]
    _ = _ := by
      conv_lhs =>
        rw [hrow, map_sub, map_smul, map_smul, he,
          macdonaldPi_modifiedMacdonald, partitionPi_indiscrete_succ j hj,
          smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
      have h1 : p⁻¹*(-t)*p = -t := by field_simp
      have h2 : p⁻¹*(1-t)*((1-q^j)*p) = (1-t)*(1-q^j) := by field_simp
      change (p⁻¹*(-t)*p) • (elementary RationalFunction 1 *
        modifiedMacdonald (Nat.Partition.indiscrete j) +
        macdonaldD 1 (modifiedMacdonald (Nat.Partition.indiscrete j))) -
        (p⁻¹*(1-t)*((1-q^j)*p)) •
          modifiedMacdonald (Nat.Partition.indiscrete (j+1)) = _
      rw [h1, h2]

theorem D0_thetaElementary_succ_commutator (m : ℕ) {j : ℕ} {f : Symmetric}
    (hf : IsHomogeneous f j) (hj : 0 < j) :
    D0 (thetaElementary (m+1) f) - thetaElementary (m+1) (D0 f) =
      macdonaldPi (divideM (elementary RationalFunction m) *
        macdonaldD 1 (macdonaldPi.symm f)) := by
  rw [thetaElementary, theta_of_isHomogeneous_pos _ hf hj,
    theta_of_isHomogeneous_pos _ (D0_isHomogeneous hf) hj,
    D0_macdonaldPi, ← D0_macdonaldPi_symm, ← map_sub]
  exact congrArg macdonaldPi
    (D0_mul_divideM_elementary_succ m (macdonaldPi.symm f))

theorem D0_thetaElementary_row_succ (m j : ℕ) (hj : 0 < j) :
    D0 (thetaElementary (m+1) (modifiedMacdonald (Nat.Partition.indiscrete j))) -
      (t+(1-t)*q^j) •
        thetaElementary (m+1) (modifiedMacdonald (Nat.Partition.indiscrete j)) =
      -t • (elementary RationalFunction 1 *
        thetaElementary m (modifiedMacdonald (Nat.Partition.indiscrete j)) +
        macdonaldD 1 (thetaElementary m (modifiedMacdonald (Nat.Partition.indiscrete j)))) -
      ((1-t)*(1-q^j)) •
        thetaElementary m (modifiedMacdonald (Nat.Partition.indiscrete (j+1))) := by
  let H := modifiedMacdonald (Nat.Partition.indiscrete j)
  let Y := macdonaldPi (macdonaldD 1 (macdonaldPi.symm H))
  have hH : IsHomogeneous H j := modifiedMacdonald_isHomogeneous _
  have hY : IsHomogeneous Y (j+1) := by
    apply macdonaldPi_isHomogeneous
    simpa only [Nat.cast_add, Nat.cast_one, Int.toNat_natCast_add_one] using
      macdonaldD_isHomogeneous 1 (macdonaldPi_symm_isHomogeneous hH)
  have hy : macdonaldPi (divideM (elementary RationalFunction m) *
      macdonaldD 1 (macdonaldPi.symm H)) = thetaElementary m Y := by
    rw [thetaElementary, theta_of_isHomogeneous_pos _ hY (by omega)]
    simp only [Y, LinearEquiv.symm_apply_apply]
  have h := D0_thetaElementary_succ_commutator m hH hj
  rw [hy, modifiedMacdonald_eigenvalue, partitionCandidateEigenvalue_indiscrete,
    map_smul] at h
  change D0 (thetaElementary (m+1) H) -
    (t+(1-t)*q^j) • thetaElementary (m+1) H = thetaElementary m Y at h
  change D0 (thetaElementary (m+1) H) -
    (t+(1-t)*q^j) • thetaElementary (m+1) H = _
  rw [h]
  dsimp only [Y, H]
  rw [macdonaldPi_D1_symm_row j hj, map_sub, map_smul, map_smul]
  rw [thetaElementary, theta_e1_add_D1]

end LeanSF.CoefficientField

