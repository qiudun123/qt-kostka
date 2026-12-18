module

public import SymmetricFunctions.FiniteMacdonaldSpectrum
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Genuine full-column shifts of the parameter-dual Macdonald basis in every finite alphabet. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel
open scoped Matrix

noncomputable def partitionColumnDiagram (N : ℕ) {n : ℕ} (μ : Nat.Partition n) : YoungDiagram :=
  YoungDiagram.ofRowLens (List.ofFn (fun i : Fin N => partitionPaddedRow μ i + 1))
    (List.sortedGE_ofFn_iff.mpr (by
      intro i j hij
      exact Nat.add_le_add_right (partitionPaddedRow_antitone μ hij) 1))

theorem partitionColumnDiagram_rows (N : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    (partitionColumnDiagram N μ).rowLens =
      List.ofFn (fun i : Fin N => partitionPaddedRow μ i + 1) := by
  apply YoungDiagram.rowLens_ofRowLens_eq_self
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact Nat.succ_pos _

theorem partitionColumnDiagram_length (N : ℕ) {n : ℕ} (μ : Nat.Partition n) :
    (partitionColumnDiagram N μ).colLen 0 = N := by
  rw [← YoungDiagram.length_rowLens, partitionColumnDiagram_rows, List.length_ofFn]

theorem partitionColumnDiagram_row (N : ℕ) {n : ℕ} (μ : Nat.Partition n) (i : Fin N) :
    (partitionColumnDiagram N μ).rowLen i = partitionPaddedRow μ i + 1 := by
  have h := congrArg (fun rows : List ℕ => rows[i.val]?.getD 0) (partitionColumnDiagram_rows N μ)
  rw [List.getElem?_eq_getElem (by simpa only [YoungDiagram.length_rowLens,
    partitionColumnDiagram_length] using i.isLt), Option.getD_some, YoungDiagram.get_rowLens] at h
  simpa [List.getElem?_ofFn, i.isLt] using h

theorem partitionColumnDiagram_card (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) : (partitionColumnDiagram N μ).card = n + N := by
  rw [← YoungDiagram.sum_rowLens_eq_card, partitionColumnDiagram_rows, List.sum_ofFn,
    Finset.sum_add_distrib]
  have hrows : ∑ i : Fin N, partitionPaddedRow μ i = n := by
    rw [Fin.sum_univ_eq_sum_range]
    exact partitionRowPrefix_stable μ hμ
  rw [hrows]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

noncomputable def partitionColumnShift (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) : Nat.Partition (n + N) :=
  (partitionColumnDiagram N μ).toPartition (partitionColumnDiagram_card N μ hμ)

theorem partitionColumnShift_diagram (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    YoungDiagram.ofPartition (partitionColumnShift N μ hμ) = partitionColumnDiagram N μ :=
  YoungDiagram.ofPartition_toPartition (partitionColumnDiagram_card N μ hμ)

theorem partitionColumnShift_length (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) : partitionLength (partitionColumnShift N μ hμ) = N := by
  rw [partitionLength, partitionColumnShift_diagram, partitionColumnDiagram_length]

theorem partitionColumnShift_row (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (i : Fin N) :
    partitionPaddedRow (partitionColumnShift N μ hμ) i = partitionPaddedRow μ i + 1 := by
  rw [partitionPaddedRow, partitionColumnShift_diagram, partitionColumnDiagram_row]

theorem partitionColumnShift_eigenvalue (N : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    partitionCandidateEigenvalue (partitionColumnShift N μ hμ) =
      q * partitionCandidateEigenvalue μ + (1 - q) * t ^ N := by
  rw [partitionCandidateEigenvalue_eq_sum_rows (partitionColumnShift N μ hμ) N
    (by rw [partitionColumnShift_length]), partitionCandidateEigenvalue_eq_sum_rows μ N hμ]
  have hs : (∑ i ∈ Finset.range N, t ^ i * q ^ partitionPaddedRow (partitionColumnShift N μ hμ) i) =
      q * ∑ i ∈ Finset.range N, t ^ i * q ^ partitionPaddedRow μ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show partitionPaddedRow (partitionColumnShift N μ hμ) i = partitionPaddedRow μ i + 1 from
      partitionColumnShift_row N μ hμ ⟨i, Finset.mem_range.mp hi⟩, pow_succ]
    ring
  rw [hs]
  ring

theorem specialize_elementary_top (N : ℕ) :
    (specialize RationalFunction N (elementary RationalFunction N)).val =
      ∏ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) RationalFunction) := by
  classical
  rw [specialize_elementary]
  change MvPolynomial.esymm (Fin N) RationalFunction N = _
  have h := Finset.powersetCard_self (Finset.univ : Finset (Fin N))
  simp only [Finset.card_univ, Fintype.card_fin] at h
  simp only [MvPolynomial.esymm, h, Finset.sum_singleton]

noncomputable def homogeneousColumnMultiply (N n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) : homogeneousSubmodule RationalFunction (n + N) :=
  ⟨f.val * elementary RationalFunction N,
    MvPolynomial.IsWeightedHomogeneous.mul f.property (elementary_isHomogeneous RationalFunction N)⟩

theorem homogeneousColumnMultiply_polynomial (N n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) :
    homogeneousPolynomialSpecialize RationalFunction N (n + N) (homogeneousColumnMultiply N n f) =
      (∏ j : Fin N, MvPolynomial.X j) * homogeneousPolynomialSpecialize RationalFunction N n f := by
  change (specialize RationalFunction N (f.val * elementary RationalFunction N)).val = _
  rw [map_mul]
  change (specialize RationalFunction N f.val).val *
    (specialize RationalFunction N (elementary RationalFunction N)).val = _
  rw [specialize_elementary_top]
  exact mul_comm _ _

theorem homogeneousColumnMultiply_finite_eigenvalue (N n : ℕ) (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    finiteD0Homogeneous 0 N (n + N)
        (homogeneousSpecialize RationalFunction N (n + N)
          (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 0 n μ))) =
      partitionCandidateEigenvalue (partitionColumnShift N μ hμ) •
        homogeneousSpecialize RationalFunction N (n + N)
          (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 0 n μ)) := by
  apply finiteHomogeneous_aeval_injective N (n + N)
  dsimp only
  rw [finiteD0Homogeneous_difference]
  change finiteMacdonaldDifference (Fin N) 0
      (homogeneousPolynomialSpecialize RationalFunction N (n + N)
        (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 0 n μ))) =
    MvPolynomial.aeval (independentNode RationalFunction)
      (partitionCandidateEigenvalue (partitionColumnShift N μ hμ) •
        homogeneousPolynomialSpecialize RationalFunction N (n + N)
          (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 0 n μ)))
  rw [homogeneousColumnMultiply_polynomial, map_smul, Algebra.smul_def,
    finiteMacdonaldDifference_fullColumn, finiteMacdonaldDifference_parameterDualMacdonald,
    partitionColumnShift_eigenvalue]
  simp only [map_add, map_mul, map_sub, map_one, map_pow, Fintype.card_fin]
  change _ =
    (algebraMap RationalFunction (IndependentVariableField (Fin N)) q *
        algebraMap RationalFunction (IndependentVariableField (Fin N)) (partitionCandidateEigenvalue μ) +
      (1 - algebraMap RationalFunction (IndependentVariableField (Fin N)) q) *
        algebraMap RationalFunction (IndependentVariableField (Fin N)) t ^ N) * _
  have hq : parameter (0 : Fin 2) = q := rfl
  have ht : parameter (0 : Fin 2).rev = t := rfl
  rw [hq, ht]
  ring

theorem finite_parameterDualMacdonald_fullColumn (N n : ℕ) (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) :
    ∃ c : RationalFunction, c ≠ 0 ∧
      (∏ j : Fin N, MvPolynomial.X j) *
          homogeneousPolynomialSpecialize RationalFunction N n (parameterDualMacdonaldBasis 0 n μ) =
        c • homogeneousPolynomialSpecialize RationalFunction N (n + N)
          (parameterDualMacdonaldBasis 0 (n + N) (partitionColumnShift N μ hμ)) := by
  classical
  let P := homogeneousSpecialize RationalFunction N (n + N)
    (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 0 n μ))
  let shifted : {ν : Nat.Partition (n + N) // partitionLength ν ≤ N} :=
    ⟨partitionColumnShift N μ hμ, by rw [partitionColumnShift_length]⟩
  let c := (finiteParameterDualMacdonaldBasis N (n + N)).repr P shifted
  have hu := finiteD0Homogeneous_eigenvector_eq_leading_smul N (n + N) shifted P
    (homogeneousColumnMultiply_finite_eigenvalue N n μ hμ)
  change P = c • finiteParameterDualMacdonaldBasis N (n + N) shifted at hu
  have hC : (∏ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) RationalFunction)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => MvPolynomial.X_ne_zero j)
  have hP : P ≠ 0 := by
    intro hz
    have hp := congrArg (fun Q : finiteHomogeneousSubmodule RationalFunction N (n + N) => Q.val.val) hz
    change homogeneousPolynomialSpecialize RationalFunction N (n + N)
      (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 0 n μ)) = 0 at hp
    rw [homogeneousColumnMultiply_polynomial] at hp
    exact (mul_ne_zero hC (finite_parameterDualMacdonald_q_ne_zero N n μ hμ)) hp
  refine ⟨c, ?_, ?_⟩
  · intro hc
    rw [hc, zero_smul] at hu
    exact hP hu
  · rw [finiteParameterDualMacdonaldBasis_apply] at hu
    have hp := congrArg (fun Q : finiteHomogeneousSubmodule RationalFunction N (n + N) => Q.val.val) hu
    change homogeneousPolynomialSpecialize RationalFunction N (n + N)
        (homogeneousColumnMultiply N n (parameterDualMacdonaldBasis 0 n μ)) =
      c • homogeneousPolynomialSpecialize RationalFunction N (n + N)
        (parameterDualMacdonaldBasis 0 (n + N) (partitionColumnShift N μ hμ)) at hp
    rw [homogeneousColumnMultiply_polynomial] at hp
    exact hp


end LeanSF.CoefficientField
