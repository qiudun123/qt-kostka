module

public import SymmetricFunctions.ModifiedMacdonaldPiIntertwining
public import SymmetricFunctions.ParameterVertexRows
public import SymmetricFunctions.ParameterCompleteAddition
public import SymmetricFunctions.DyckPolynomialSeed
public import SymmetricFunctions.DyckMarkedDescent
public import SymmetricFunctions.MacdonaldDegreeOne
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Concrete first deformation of the marked seed. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem addM_parameterComplete_split (i : Fin 2) (n : ℕ) :
    addMAlphabet (parameterComplete i n) =
      parameter i.rev • Polynomial.C (parameterComplete i n) +
        (1 - parameter i.rev) • addOneMinusParameterAlphabet i (parameterComplete i n) := by
  apply Polynomial.ext
  intro r
  rw [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_smul,
    coeff_addM_parameterComplete, coeff_addOneMinusParameter_parameterComplete]
  by_cases hr : r ≤ n
  · rw [ite_eq_left hr, ite_eq_left hr]
    by_cases hz : r = 0
    · subst r
      rw [ite_eq_left rfl, Polynomial.coeff_C, ite_eq_left rfl,
        Nat.sub_zero, one_smul, sub_smul, one_smul]
      abel
    · rw [ite_eq_right hz, Polynomial.coeff_C, ite_eq_right hz, smul_zero, zero_add]
  · have hz : r ≠ 0 := by omega
    rw [ite_eq_right hr, ite_eq_right hr, Polynomial.coeff_C, ite_eq_right hz,
      smul_zero, smul_zero, add_zero]

theorem macdonaldD_one_parameterComplete_split (i : Fin 2) (n : ℕ) :
    macdonaldD 1 (parameterComplete i n) =
      -(parameter i.rev • (elementary RationalFunction 1 * parameterComplete i n)) +
        (1 - parameter i.rev) • parameterD i 1 (parameterComplete i n) := by
  change polynomialCoefficientContract RationalFunction Symmetric
    (fun r => signedElementaryInt RationalFunction (1 + r))
      (addMAlphabet (parameterComplete i n)) = _
  rw [addM_parameterComplete_split, map_add, map_smul, map_smul,
    polynomialCoefficientContract_C]
  change parameter i.rev • (signedElementaryInt RationalFunction 1 * parameterComplete i n) + _ = _
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, signedElementaryInt_natCast]
  simp only [pow_one, neg_one_smul, neg_mul, smul_neg]
  rfl

theorem macdonaldD_one_row (n : ℕ) :
    macdonaldD 1 (modifiedMacdonald (Nat.Partition.indiscrete n)) =
      -(t • (elementary RationalFunction 1 *
        modifiedMacdonald (Nat.Partition.indiscrete n))) -
        (1 - t) • modifiedMacdonald (Nat.Partition.indiscrete (n + 1)) := by
  rw [modifiedMacdonald_indiscrete, map_smul, macdonaldD_one_parameterComplete_split]
  have hp : geometricCompleteDenominator RationalFunction q n •
      parameterD 0 1 (parameterComplete 0 n) =
        -modifiedMacdonald (Nat.Partition.indiscrete (n + 1)) := by
    rw [← map_smul, ← modifiedMacdonald_indiscrete, parameterD_one_row]
  change geometricCompleteDenominator RationalFunction q n •
    (-(t • (elementary RationalFunction 1 * parameterComplete 0 n)) +
      (1 - t) • parameterD 0 1 (parameterComplete 0 n)) = _
  rw [smul_add, smul_neg, smul_comm, ← mul_smul_comm, ← modifiedMacdonald_indiscrete,
    smul_comm (geometricCompleteDenominator RationalFunction q n) (1 - t), hp, smul_neg]
  simp only [sub_eq_add_neg]

theorem thetaElementary_one_row (n : ℕ) :
    (1 - q) • thetaElementary 1 (modifiedMacdonald (Nat.Partition.indiscrete n)) =
      elementary RationalFunction 1 * modifiedMacdonald (Nat.Partition.indiscrete n) -
        modifiedMacdonald (Nat.Partition.indiscrete (n + 1)) := by
  cases n with
  | zero =>
    rw [modifiedMacdonald_zero, thetaElementary_one_input, ite_eq_right (by decide), smul_zero]
    rw [Nat.zero_add, modifiedMacdonald_one, mul_one, sub_self]
  | succ n =>
    have hz : zeroAlphabet RationalFunction
        (modifiedMacdonald (Nat.Partition.indiscrete (n + 1))) = 0 :=
      zeroAlphabet_of_isHomogeneous_pos RationalFunction
        (modifiedMacdonald_isHomogeneous _) (Nat.succ_pos n)
    have h := scaled_thetaElementary_one _ hz
    rw [macdonaldD_one_row] at h
    have hM : M = (1 - t) * (1 - q) := by unfold M; ring
    rw [hM, mul_smul] at h
    have ht : 1 - t ≠ 0 := by
      simpa only [pow_one, t] using one_sub_parameter_pow_ne_zero 1 1 Nat.zero_lt_one
    apply (smul_right_injective _ ht)
    change (1 - t) • ((1 - q) • thetaElementary 1
      (modifiedMacdonald (Nat.Partition.indiscrete (n + 1)))) =
        (1 - t) • (elementary RationalFunction 1 *
          modifiedMacdonald (Nat.Partition.indiscrete (n + 1)) -
            modifiedMacdonald (Nat.Partition.indiscrete (n + 1 + 1)))
    rw [h]
    simp only [smul_sub, sub_smul, one_smul]
    abel

end LeanSF.CoefficientField

namespace LeanSF.CoefficientField.DyckPolynomial

open SymmetricFunction

theorem initialExponent_add {j : ℕ} (d e : Fin (j + 1) →₀ ℕ) :
    initialExponent (d + e) = initialExponent d + initialExponent e := by
  ext i
  simp only [initialExponent_apply, Finsupp.add_apply]

theorem initialExponent_single_castSucc {j : ℕ} (i : Fin j) (n : ℕ) :
    initialExponent (Finsupp.single i.castSucc n) = Finsupp.single i n := by
  ext k
  simp only [initialExponent_apply, Finsupp.single_apply]
  by_cases h : i = k
  · subst i
    simp only
  · have hs : i.castSucc ≠ k.castSucc := by
      intro hh
      exact h (Fin.ext (congrArg (fun a : Fin (j + 1) => a.val) hh))
    rw [ite_eq_right h, ite_eq_right hs]

theorem initialExponent_single_last (j n : ℕ) :
    initialExponent (Finsupp.single (Fin.last j) n) = 0 := by
  ext k
  simp only [initialExponent_apply, Finsupp.single_apply, Finsupp.zero_apply]
  exact ite_eq_right (ne_of_gt (Fin.castSucc_lt_last k))

theorem lower_X_last_markedMonomial (j : ℕ) (f : Symmetric) :
    lower j (MvPolynomial.X (Fin.last j) * markedMonomial (j + 1) f) =
      markedMonomial j (parameterD 0 2 f) := by
  rw [markedMonomial, ← pow_one (MvPolynomial.X (Fin.last j)),
    ← MvPolynomial.monomial_single_add, lower_monomial,
    initialExponent_add, initialExponent_single_last, zero_add, initialExponent_marked]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, markedExponent_apply]
  rfl

noncomputable def markedSum (j : ℕ) : Level j := ∑ i : Fin j, MvPolynomial.X i

theorem lower_markedSum_mul (j : ℕ) (F : Level (j + 1)) :
    lower j (markedSum (j + 1) * F) =
      markedSum j * lower j F + lower j (MvPolynomial.X (Fin.last j) * F) := by
  classical
  rw [markedSum, Fin.sum_univ_castSucc, add_mul, map_add, Finset.sum_mul, map_sum]
  congr 1
  rw [markedSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact lower_X_castSucc_mul i F

theorem markedMonomial_add (j : ℕ) (f g : Symmetric) :
    markedMonomial j (f + g) = markedMonomial j f + markedMonomial j g :=
  (MvPolynomial.monomial (markedExponent j)).map_add f g

theorem markedMonomial_smul (j : ℕ) (a : RationalFunction) (f : Symmetric) :
    markedMonomial j (a • f) = a • markedMonomial j f :=
  ((MvPolynomial.monomial (markedExponent j)).restrictScalars RationalFunction).map_smul a f

theorem lowerAll_markedSum_commutator (j : ℕ) (f : Symmetric) :
    (1 - q) • lowerAll j (markedSum j * markedMonomial j f) =
      lowerAll j (markedMonomial j (elementary RationalFunction 1 * f)) -
        elementary RationalFunction 1 * lowerAll j (markedMonomial j f) := by
  classical
  induction j generalizing f with
  | zero =>
    simp only [markedSum, Finset.univ_eq_empty, Finset.sum_empty, zero_mul,
      map_zero, smul_zero, lowerAll_markedMonomial, Function.iterate_zero_apply, sub_self]
  | succ j ih =>
    change (1 - q) • lowerAll j (lower j (markedSum (j + 1) * markedMonomial (j + 1) f)) =
      lowerAll j (lower j (markedMonomial (j + 1) (elementary RationalFunction 1 * f))) -
        elementary RationalFunction 1 * lowerAll j (lower j (markedMonomial (j + 1) f))
    rw [lower_markedSum_mul, lower_markedMonomial, lower_X_last_markedMonomial,
      map_add, smul_add, ih, lower_markedMonomial]
    have hc := parameterD_commutator_elementary_one 0 1 f
    change parameterD 0 1 (elementary RationalFunction 1 * f) -
      elementary RationalFunction 1 * parameterD 0 1 f = (1 - q) • parameterD 0 2 f at hc
    rw [eq_add_of_sub_eq hc, markedMonomial_add, markedMonomial_smul, map_add, map_smul]
    abel

noncomputable def seedFirstOrder (j : ℕ) : Level j :=
  -(markedSum j * markedMonomial j ((-1 : RationalFunction) ^ j • 1))

theorem lowerAll_signed_markedMonomial_row (j n : ℕ) :
    lowerAll j (markedMonomial j ((-1 : RationalFunction) ^ j •
      modifiedMacdonald (Nat.Partition.indiscrete n))) =
        modifiedMacdonald (Nat.Partition.indiscrete (n + j)) := by
  rw [markedMonomial_smul, map_smul, lowerAll_markedMonomial_row, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

theorem lowerAll_seedFirstOrder_scaled (j : ℕ) :
    (1 - q) • lowerAll j (seedFirstOrder j) =
      elementary RationalFunction 1 * modifiedMacdonald (Nat.Partition.indiscrete j) -
        modifiedMacdonald (Nat.Partition.indiscrete (j + 1)) := by
  rw [seedFirstOrder, map_neg, smul_neg, lowerAll_markedSum_commutator, lowerAll_seed]
  have hx : elementary RationalFunction 1 * ((-1 : RationalFunction) ^ j • (1 : Symmetric)) =
      (-1 : RationalFunction) ^ j • modifiedMacdonald (Nat.Partition.indiscrete 1) := by
    rw [modifiedMacdonald_one, mul_smul_comm, mul_one]
  rw [hx, lowerAll_signed_markedMonomial_row, Nat.add_comm 1 j, neg_sub]

theorem lowerAll_seedFirstOrder (j : ℕ) :
    lowerAll j (seedFirstOrder j) =
      thetaElementary 1 (modifiedMacdonald (Nat.Partition.indiscrete j)) := by
  have hq : 1 - q ≠ 0 := by
    simpa only [pow_one, q] using one_sub_parameter_pow_ne_zero 0 1 Nat.zero_lt_one
  apply smul_right_injective _ hq
  change (1 - q) • lowerAll j (seedFirstOrder j) =
    (1 - q) • thetaElementary 1 (modifiedMacdonald (Nat.Partition.indiscrete j))
  rw [lowerAll_seedFirstOrder_scaled, thetaElementary_one_row]

noncomputable def deformedFirstOrder (j : ℕ) : Level j := -markedSum j

@[simp] theorem deformedFirstOrder_zero : deformedFirstOrder 0 = 0 := by
  classical
  simp only [deformedFirstOrder, markedSum, Finset.univ_eq_empty, Finset.sum_empty]
  exact @neg_zero (Level 0) inferInstance

theorem deformedFirstOrder_recursion (j : ℕ) :
    deformedFirstOrder (j + 1) =
      raiseStar j (deformedFirstOrder j) - MvPolynomial.X 0 := by
  classical
  simp only [deformedFirstOrder, markedSum, map_neg, map_sum, raiseStar_X]
  rw [Fin.sum_univ_succ]
  abel

theorem markedSum_rename (j : ℕ) (e : Equiv.Perm (Fin j)) :
    MvPolynomial.rename e (markedSum j) = markedSum j := by
  classical
  simp only [markedSum, map_sum, MvPolynomial.rename_X]
  exact Equiv.sum_comp e (fun i : Fin j => (MvPolynomial.X i : Level j))

theorem deformedFirstOrder_rename (j : ℕ) (e : Equiv.Perm (Fin j)) :
    MvPolynomial.rename e (deformedFirstOrder j) = deformedFirstOrder j := by
  rw [deformedFirstOrder, map_neg, markedSum_rename]

end LeanSF.CoefficientField.DyckPolynomial
