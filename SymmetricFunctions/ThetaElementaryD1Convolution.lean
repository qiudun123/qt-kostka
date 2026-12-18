module

public import SymmetricFunctions.DyckThetaModes
public import SymmetricFunctions.DyckOneMarkProjection
public import SymmetricFunctions.PiConjugateModeTheta
public import SymmetricFunctions.D0DegreeNonresonance
import all Mathlib.RingTheory.OreLocalization.Basic
import Mathlib.Tactic.LinearCombination
public import SymmetricFunctions.MacdonaldElementaryFiniteModeConvolution
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## ThetaElementaryFiniteConjugation -/

section

/-! A finite nabla convolution identifies the actual elementary Theta operators
by their D0 recurrence and separation of spectra in different total degrees. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def finiteThetaMultiply (k : ℕ) : Module.End RationalFunction Symmetric :=
  LinearMap.mulLeft RationalFunction (divideM (elementary RationalFunction k))

theorem finiteThetaMultiply_apply (k : ℕ) (f : Symmetric) :
    finiteThetaMultiply k f = divideM (elementary RationalFunction k) * f := rfl

noncomputable def finiteThetaConjugate (k : ℕ) : Module.End RationalFunction Symmetric :=
  nabla.toLinearMap.comp ((finiteThetaMultiply k).comp nabla.symm.toLinearMap)

theorem finiteThetaConjugate_apply (k : ℕ) (f : Symmetric) :
    finiteThetaConjugate k f = nabla (finiteThetaMultiply k (nabla.symm f)) := rfl

noncomputable def thetaElementaryFiniteConjugation (k : ℕ) :
    Module.End RationalFunction Symmetric :=
  ∑ i ∈ Finset.range (k + 1), (-1 : RationalFunction) ^ i •
    (finiteThetaMultiply (k - i) * finiteThetaConjugate i)

theorem thetaElementaryFiniteConjugation_apply (k : ℕ) (f : Symmetric) :
    thetaElementaryFiniteConjugation k f =
      ∑ i ∈ Finset.range (k + 1), (-1 : RationalFunction) ^ i •
        finiteThetaMultiply (k - i) (finiteThetaConjugate i f) := by
  simp only [thetaElementaryFiniteConjugation, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply]

theorem finiteThetaMultiply_zero : finiteThetaMultiply 0 = 1 := by
  apply LinearMap.ext
  intro f
  simp only [finiteThetaMultiply_apply, elementary_zero, map_one, one_mul,
    Module.End.one_apply]

theorem finiteThetaConjugate_zero : finiteThetaConjugate 0 = 1 := by
  apply LinearMap.ext
  intro f
  rw [finiteThetaConjugate_apply, finiteThetaMultiply_zero, Module.End.one_apply,
    LinearEquiv.apply_symm_apply, Module.End.one_apply]

theorem thetaElementaryFiniteConjugation_zero : thetaElementaryFiniteConjugation 0 = 1 := by
  simp only [thetaElementaryFiniteConjugation, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero,
    pow_zero, one_smul, finiteThetaMultiply_zero, finiteThetaConjugate_zero, mul_one]

theorem finiteThetaMultiply_isHomogeneous (k : ℕ) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) : IsHomogeneous (finiteThetaMultiply k f) (k + n) :=
  (divideM_isHomogeneous (elementary_isHomogeneous RationalFunction k)).mul hf

theorem finiteThetaConjugate_isHomogeneous (k : ℕ) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) : IsHomogeneous (finiteThetaConjugate k f) (k + n) :=
  nabla_isHomogeneous (finiteThetaMultiply_isHomogeneous k (nabla_symm_isHomogeneous hf))

theorem thetaElementaryFiniteConjugation_isHomogeneous (k : ℕ) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) : IsHomogeneous (thetaElementaryFiniteConjugation k f) (k + n) := by
  rw [thetaElementaryFiniteConjugation_apply]
  apply (homogeneousSubmodule RationalFunction (k + n)).sum_mem
  intro i hi
  apply (homogeneousSubmodule RationalFunction (k + n)).smul_mem
  have h := finiteThetaMultiply_isHomogeneous (k - i) (finiteThetaConjugate_isHomogeneous i hf)
  have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
  rw [show (k - i) + (i + n) = k + n by omega] at h
  exact h

theorem finiteThetaConjugate_commutes_macdonaldD_one (i : ℕ) (f : Symmetric) :
    finiteThetaConjugate i (macdonaldD 1 f) = macdonaldD 1 (finiteThetaConjugate i f) := by
  simp only [finiteThetaConjugate_apply, finiteThetaMultiply_apply,
    macdonaldD_one_eq_nabla_conjugate, map_neg, LinearEquiv.symm_apply_apply]
  congr 2
  ring

theorem D0_nabla_apply (f : Symmetric) : D0 (nabla f) = nabla (D0 f) := by
  have h : Commute D0 nabla.toLinearMap := by
    rw [D0_eq_modifiedMacdonaldSpectral, nabla_eq_spectral]
    exact modifiedMacdonaldSpectral_commute _ _
  exact DFunLike.congr_fun h.eq f

theorem nabla_symm_D0_apply (f : Symmetric) :
    nabla.symm (D0 f) = D0 (nabla.symm f) := by
  have h := congrArg nabla.symm (D0_nabla_apply (nabla.symm f))
  simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using h

noncomputable def finiteThetaGenerator : Module.End RationalFunction Symmetric := by
  letI : AddCommGroup Symmetric := inferInstance
  exact macdonaldD 1 - nabla.toLinearMap.comp ((macdonaldD 1).comp nabla.symm.toLinearMap)

theorem finiteThetaGenerator_apply (f : Symmetric) :
    finiteThetaGenerator f = macdonaldD 1 f - nabla (macdonaldD 1 (nabla.symm f)) := rfl

theorem scaled_finiteThetaGenerator (f : Symmetric) :
    M • finiteThetaGenerator f =
      M • macdonaldD 1 f + D0 (macdonaldD 1 f) - macdonaldD 1 (D0 f) := by
  have h := congrArg nabla (macdonaldD_commutator_elementary_one 0 (nabla.symm f))
  change nabla (D0 (elementary RationalFunction 1 * nabla.symm f) -
    elementary RationalFunction 1 * D0 (nabla.symm f)) =
      nabla (M • macdonaldD 1 (nabla.symm f)) at h
  rw [map_sub, map_smul, ← D0_nabla_apply, nabla_elementary_one_intertwining,
    nabla_elementary_one_intertwining, ← nabla_symm_D0_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_neg] at h
  rw [finiteThetaGenerator_apply, smul_sub, ← h]
  abel

theorem finiteThetaGenerator_eq_piConjugateD_one {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) (hn : 0 < n) :
    finiteThetaGenerator f = piConjugateD 1 f := by
  have h := (scaled_finiteThetaGenerator f).trans
    (DyckPolynomial.scaled_piConjugateD_one_of_isHomogeneous hf hn).symm
  have hz : M • (finiteThetaGenerator f - piConjugateD 1 f) = 0 := by
    rw [smul_sub]
    change M • finiteThetaGenerator f -
      M • macdonaldPi (macdonaldD 1 (macdonaldPi.symm f)) = 0
    rw [h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left M_ne_zero)

theorem finiteThetaGenerator_one : finiteThetaGenerator (1 : Symmetric) = 0 := by
  have hD : macdonaldD 1 (1 : Symmetric) = -elementary RationalFunction 1 := by
    simpa only [Nat.cast_one, pow_one, neg_one_smul] using macdonaldD_one_nat 1
  rw [finiteThetaGenerator_apply, nabla_symm_one, hD, map_neg,
    nabla_elementary_one, sub_self]

theorem D0_finiteThetaMultiply_succ (k : ℕ) (f : Symmetric) :
    D0 (finiteThetaMultiply (k + 1) f) - finiteThetaMultiply (k + 1) (D0 f) =
      finiteThetaMultiply k (macdonaldD 1 f) := by
  exact macdonaldD_mul_divideM_elementary_succ 0 k f

theorem D0_finiteThetaConjugate_succ (k : ℕ) (f : Symmetric) :
    D0 (finiteThetaConjugate (k + 1) f) - finiteThetaConjugate (k + 1) (D0 f) =
      finiteThetaConjugate k (nabla (macdonaldD 1 (nabla.symm f))) := by
  rw [finiteThetaConjugate_apply, finiteThetaConjugate_apply,
    D0_nabla_apply, nabla_symm_D0_apply, ← map_sub,
    D0_finiteThetaMultiply_succ, finiteThetaConjugate_apply,
    LinearEquiv.symm_apply_apply]

theorem D0_thetaElementaryFiniteConjugation_succ (k : ℕ) (f : Symmetric) :
    D0 (thetaElementaryFiniteConjugation (k + 1) f) -
        thetaElementaryFiniteConjugation (k + 1) (D0 f) =
      thetaElementaryFiniteConjugation k (finiteThetaGenerator f) := by
  let : AddCommGroup Symmetric := inferInstance
  have hfirst :
      (∑ i ∈ Finset.range (k + 1 + 1), (-1 : RationalFunction) ^ i •
        (D0 (finiteThetaMultiply (k + 1 - i) (finiteThetaConjugate i f)) -
          finiteThetaMultiply (k + 1 - i) (D0 (finiteThetaConjugate i f)))) =
        thetaElementaryFiniteConjugation k (macdonaldD 1 f) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, finiteThetaMultiply_zero, Module.End.one_apply,
      sub_self, smul_zero, add_zero]
    rw [thetaElementaryFiniteConjugation_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
    rw [show k + 1 - i = (k - i) + 1 by omega, D0_finiteThetaMultiply_succ,
      ← finiteThetaConjugate_commutes_macdonaldD_one]
  have hsecond :
      (∑ i ∈ Finset.range (k + 1 + 1), (-1 : RationalFunction) ^ i •
        finiteThetaMultiply (k + 1 - i)
          (D0 (finiteThetaConjugate i f) - finiteThetaConjugate i (D0 f))) =
        -thetaElementaryFiniteConjugation k (nabla (macdonaldD 1 (nabla.symm f))) := by
    rw [Finset.sum_range_succ']
    simp only [finiteThetaConjugate_zero, Module.End.one_apply, sub_self,
      map_zero, smul_zero, add_zero, Nat.add_sub_add_right]
    rw [thetaElementaryFiniteConjugation_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [D0_finiteThetaConjugate_succ]
    simp only [pow_succ, mul_neg_one, neg_smul]
  have hsplit :
      D0 (thetaElementaryFiniteConjugation (k + 1) f) -
          thetaElementaryFiniteConjugation (k + 1) (D0 f) =
        (∑ i ∈ Finset.range (k + 1 + 1), (-1 : RationalFunction) ^ i •
          (D0 (finiteThetaMultiply (k + 1 - i) (finiteThetaConjugate i f)) -
            finiteThetaMultiply (k + 1 - i) (D0 (finiteThetaConjugate i f)))) +
        (∑ i ∈ Finset.range (k + 1 + 1), (-1 : RationalFunction) ^ i •
          finiteThetaMultiply (k + 1 - i)
            (D0 (finiteThetaConjugate i f) - finiteThetaConjugate i (D0 f))) := by
    rw [thetaElementaryFiniteConjugation_apply, thetaElementaryFiniteConjugation_apply,
      map_sum]
    simp only [map_smul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [map_sub, smul_sub]
    abel
  rw [hsplit, hfirst, hsecond, finiteThetaGenerator_apply, map_sub]
  abel

theorem thetaElementaryFiniteConjugation_succ_one (k : ℕ) :
    thetaElementaryFiniteConjugation (k + 1) (1 : Symmetric) = 0 := by
  have hD := D0_thetaElementaryFiniteConjugation_succ k (1 : Symmetric)
  rw [D0_one, finiteThetaGenerator_one, map_zero] at hD
  have h1 : IsHomogeneous (1 : Symmetric) 0 := by
    simpa only [elementary_zero] using elementary_isHomogeneous RationalFunction 0
  have hhom : IsHomogeneous (thetaElementaryFiniteConjugation (k + 1) (1 : Symmetric))
      (k + 1) := by
    simpa only [Nat.add_zero] using
      thetaElementaryFiniteConjugation_isHomogeneous (k + 1) h1
  have he : partitionCandidateEigenvalue (Nat.Partition.indiscrete 0) = 1 := by
    rw [partitionCandidateEigenvalue_indiscrete]
    change t + (1 - t) * q ^ 0 = 1
    ring
  apply D0_homogeneous_eigen_eq_zero 1 (fun μ => ?_) hhom
  · simpa only [one_smul] using sub_eq_zero.mp hD
  · intro h
    exact partitionCandidateEigenvalue_ne_of_degree_ne (by omega : k + 1 ≠ 0)
      μ (Nat.Partition.indiscrete 0) (h.trans he.symm)

theorem thetaElementaryFiniteConjugation_eq (k : ℕ) :
    thetaElementaryFiniteConjugation k = thetaElementary k := by
  let : AddCommGroup Symmetric := inferInstance
  induction k with
  | zero => rw [thetaElementaryFiniteConjugation_zero, thetaElementary_zero]
  | succ k ih =>
      apply modifiedMacdonaldGlobalBasis.ext
      rintro ⟨n, μ⟩
      rw [modifiedMacdonaldGlobalBasis_apply]
      by_cases hn : n = 0
      · subst n
        rw [modifiedMacdonald_zero, thetaElementaryFiniteConjugation_succ_one,
          thetaElementary_one_input, ite_eq_right (by omega)]
      · have hp : 0 < n := Nat.pos_of_ne_zero hn
        have hf := modifiedMacdonald_isHomogeneous μ
        have hF := D0_thetaElementaryFiniteConjugation_succ k (modifiedMacdonald μ)
        rw [ih, finiteThetaGenerator_eq_piConjugateD_one hf hp] at hF
        have hT := piConjugateD_thetaElementary_succ_commutator 0 k hf hp
        simp only [piConjugateD_zero] at hT
        rw [modifiedMacdonald_eigenvalue, map_smul] at hF hT
        have hhom : IsHomogeneous
            (thetaElementaryFiniteConjugation (k + 1) (modifiedMacdonald μ) -
              thetaElementary (k + 1) (modifiedMacdonald μ)) ((k + 1) + n) :=
          (thetaElementaryFiniteConjugation_isHomogeneous (k + 1) hf).sub
            (thetaElementary_isHomogeneous (k + 1) hf)
        have hD : D0
            (thetaElementaryFiniteConjugation (k + 1) (modifiedMacdonald μ) -
              thetaElementary (k + 1) (modifiedMacdonald μ)) =
            partitionCandidateEigenvalue μ •
              (thetaElementaryFiniteConjugation (k + 1) (modifiedMacdonald μ) -
                thetaElementary (k + 1) (modifiedMacdonald μ)) := by
          rw [map_sub, smul_sub]
          linear_combination hF - hT
        apply sub_eq_zero.mp
        exact D0_homogeneous_eigen_eq_zero (partitionCandidateEigenvalue μ)
          (fun ν => partitionCandidateEigenvalue_ne_of_degree_ne
            (by omega : (k + 1) + n ≠ n) ν μ) hhom hD

end LeanSF.CoefficientField

end

/-! ## ThetaElementaryD1Convolution -/

section

/-! The actual all-order elementary Theta-D1 identity, including constants. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem thetaElementary_macdonaldD_one (k : ℕ) (f : Symmetric) :
    thetaElementary k (macdonaldD 1 f) =
      ∑ h ∈ Finset.range (k + 1), (-1 : RationalFunction) ^ h •
        macdonaldD ((h : ℤ) + 1) (thetaElementary (k - h) f) := by
  simpa only [← finiteThetaMultiply_apply, ← thetaElementaryFiniteConjugation_apply,
    thetaElementaryFiniteConjugation_eq] using
    divideM_elementary_convolution_commuting_D1 finiteThetaConjugate
      finiteThetaConjugate_commutes_macdonaldD_one k f

theorem thetaElementary_elementary_one (k : ℕ) :
    thetaElementary k (elementary RationalFunction 1) =
      elementary RationalFunction (k + 1) := by
  let : AddCommGroup Symmetric := inferInstance
  have h := thetaElementary_macdonaldD_one k (1 : Symmetric)
  have hD : macdonaldD 1 (1 : Symmetric) = -elementary RationalFunction 1 := by
    simpa only [Nat.cast_one, pow_one, neg_one_smul] using macdonaldD_one_nat 1
  have hsum :
      (∑ h ∈ Finset.range (k + 1), (-1 : RationalFunction) ^ h •
        macdonaldD ((h : ℤ) + 1) (thetaElementary (k - h) (1 : Symmetric))) =
        -elementary RationalFunction (k + 1) := by
    rw [Finset.sum_eq_single k]
    · rw [Nat.sub_self, thetaElementary_zero, Module.End.one_apply]
      have hDk := macdonaldD_one_nat (k + 1)
      rw [Nat.cast_add, Nat.cast_one] at hDk
      rw [hDk, smul_smul, ← pow_add]
      have hs : (-1 : RationalFunction) ^ (k + (k + 1)) = -1 := by
        rw [show k + (k + 1) = 2 * k + 1 by omega, pow_succ, pow_mul]
        norm_num
      rw [hs, neg_one_smul]
    · intro h hh hne
      have hhk : h ≤ k := by have := Finset.mem_range.mp hh; omega
      rw [thetaElementary_one_input, ite_eq_right (by omega : k - h ≠ 0),
        map_zero, smul_zero]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr (by omega)))
  rw [hD, map_neg, hsum] at h
  exact neg_injective h

end LeanSF.CoefficientField

end

