module

public import SymmetricFunctions.MacdonaldPiNabla
public import SymmetricFunctions.D0Operator
import all Mathlib.RingTheory.OreLocalization.Basic
public import SymmetricFunctions.ModifiedMacdonaldPieriSupport
public import SymmetricFunctions.ThetaBridgeReductions

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## ModifiedMacdonaldOneBoxSupport -/

section

/-! Exact spectral-coordinate and diagram calculations for the one-box
Macdonald problem. These results do not assume a Pieri coefficient formula. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem diagram_oneBox_exists {D E : YoungDiagram} (hDE : D ≤ E)
    (hcard : E.card = D.card + 1) :
    ∃ c : ℕ × ℕ, c ∉ D.cells ∧ E.cells = insert c D.cells := by
  obtain ⟨c, hc, he⟩ := Finset.exists_eq_insert_iff.mpr
    (show D.cells ⊆ E.cells ∧ D.cells.card + 1 = E.cells.card from ⟨hDE, hcard.symm⟩)
  exact ⟨c, hc, he.symm⟩

theorem diagramB_oneBox {D E : YoungDiagram} {c : ℕ × ℕ}
    (hc : c ∉ D.cells) (hE : E.cells = insert c D.cells) :
    diagramB E = diagramB D + cellParameterWeight c := by
  rw [diagramB_eq_sum, hE, Finset.sum_insert hc, diagramB_eq_sum]
  exact add_comm _ _

theorem diagramPi_oneBox {D E : YoungDiagram} (hD : 0 < D.card)
    {c : ℕ × ℕ} (hc : c ∉ D.cells) (hE : E.cells = insert c D.cells) :
    diagramPi E = (1 - cellParameterWeight c) * diagramPi D := by
  have hc0 : c ≠ (0, 0) := by
    intro h
    subst c
    exact hc ((diagramOrigin_mem_iff D).mpr hD)
  have hc' : c ∉ D.cells.erase (0, 0) := by
    exact fun h => hc (Finset.mem_erase.mp h).2
  simp only [diagramPi, hE, Finset.erase_insert_of_ne hc0,
    Finset.prod_insert hc']

theorem partitionPi_oneBox {n : ℕ} (hn : 0 < n) (μ : Nat.Partition n)
    (ν : Nat.Partition (n + 1)) (hμν : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν) :
    partitionPi ν = (1 + partitionB μ - partitionB ν) * partitionPi μ := by
  obtain ⟨c, hc, hν⟩ := diagram_oneBox_exists hμν
    (by simp only [YoungDiagram.card_ofPartition])
  have hB := diagramB_oneBox hc hν
  have hPi := diagramPi_oneBox (by simpa only [YoungDiagram.card_ofPartition] using hn) hc hν
  change diagramPi _ = (1 + diagramB _ - diagramB _) * diagramPi _
  rw [hPi, hB]
  congr 1
  ring

theorem modifiedMacdonaldSpectral_repr
    (a : (Σ n, Nat.Partition n) → RationalFunction) (f : Symmetric)
    (ν : Σ n, Nat.Partition n) :
    modifiedMacdonaldGlobalBasis.repr (modifiedMacdonaldSpectral a f) ν =
      a ν * modifiedMacdonaldGlobalBasis.repr f ν := by
  with_unfolding_all
    have h : (modifiedMacdonaldGlobalBasis.coord ν).comp (modifiedMacdonaldSpectral a) =
        a ν • modifiedMacdonaldGlobalBasis.coord ν := by
      apply modifiedMacdonaldGlobalBasis.ext
      intro μ
      change modifiedMacdonaldGlobalBasis.coord ν
        (basisDiagonalOperator modifiedMacdonaldGlobalBasis a
          (modifiedMacdonaldGlobalBasis μ)) = _
      rw [basisDiagonalOperator_basis]
      simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
        LinearMap.smul_apply, smul_eq_mul]
      by_cases hμν : μ = ν
      · simp only [hμν, ite_true]
      · simp only [hμν, ite_false, mul_zero]
    exact DFunLike.congr_fun h f

theorem D0_modifiedMacdonald_repr (f : Symmetric) (ν : Σ n, Nat.Partition n) :
    modifiedMacdonaldGlobalBasis.repr (D0 f) ν =
      partitionCandidateEigenvalue ν.2 * modifiedMacdonaldGlobalBasis.repr f ν := by
  rw [D0_eq_modifiedMacdonaldSpectral, modifiedMacdonaldSpectral_repr]

theorem macdonaldPi_modifiedMacdonald_repr (f : Symmetric) (ν : Σ n, Nat.Partition n) :
    modifiedMacdonaldGlobalBasis.repr (macdonaldPi f) ν =
      partitionPi ν.2 * modifiedMacdonaldGlobalBasis.repr f ν := by
  change modifiedMacdonaldGlobalBasis.repr (macdonaldPi.toLinearMap f) ν = _
  rw [macdonaldPi_eq_spectral, modifiedMacdonaldSpectral_repr]

theorem macdonaldD_one_modifiedMacdonald_repr {n : ℕ} (μ : Nat.Partition n)
    (ν : Σ m, Nat.Partition m) :
    modifiedMacdonaldGlobalBasis.repr (macdonaldD 1 (modifiedMacdonald μ)) ν =
      (partitionB μ - partitionB ν.2) *
        modifiedMacdonaldGlobalBasis.repr
          (elementary RationalFunction 1 * modifiedMacdonald μ) ν := by
  have h := congrArg (fun f : Symmetric => modifiedMacdonaldGlobalBasis.repr f ν)
    (macdonaldD_commutator_elementary_one 0 (modifiedMacdonald μ))
  change modifiedMacdonaldGlobalBasis.repr
      (D0 (elementary RationalFunction 1 * modifiedMacdonald μ) -
        elementary RationalFunction 1 * D0 (modifiedMacdonald μ)) ν = _ at h
  simp only [map_sub, Finsupp.sub_apply, D0_modifiedMacdonald_repr,
    modifiedMacdonald_eigenvalue, mul_smul_comm, map_smul,
    Finsupp.smul_apply, smul_eq_mul] at h
  have hEig : partitionCandidateEigenvalue ν.2 - partitionCandidateEigenvalue μ =
      M * (partitionB μ - partitionB ν.2) := by
    simp only [partitionCandidateEigenvalue, diagramCandidateEigenvalue, partitionB]
    ring
  apply mul_left_cancel₀ M_ne_zero
  calc
    M * modifiedMacdonaldGlobalBasis.repr (macdonaldD 1 (modifiedMacdonald μ)) ν =
        (partitionCandidateEigenvalue ν.2 - partitionCandidateEigenvalue μ) *
          modifiedMacdonaldGlobalBasis.repr
            (elementary RationalFunction 1 * modifiedMacdonald μ) ν := by
      rw [sub_mul]
      exact h.symm
    _ = M * ((partitionB μ - partitionB ν.2) *
        modifiedMacdonaldGlobalBasis.repr
          (elementary RationalFunction 1 * modifiedMacdonald μ) ν) := by
      rw [hEig, mul_assoc]

theorem macdonaldPi_elementary_one_residual_repr {n : ℕ} (μ : Nat.Partition n)
    (ν : Σ m, Nat.Partition m) :
    modifiedMacdonaldGlobalBasis.repr
        (macdonaldPi (elementary RationalFunction 1 * modifiedMacdonald μ) -
          (elementary RationalFunction 1 * macdonaldPi (modifiedMacdonald μ) +
            macdonaldD 1 (macdonaldPi (modifiedMacdonald μ)))) ν =
      (partitionPi ν.2 - (1 + partitionB μ - partitionB ν.2) * partitionPi μ) *
        modifiedMacdonaldGlobalBasis.repr
          (elementary RationalFunction 1 * modifiedMacdonald μ) ν := by
  simp only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply,
    macdonaldPi_modifiedMacdonald_repr, macdonaldPi_modifiedMacdonald,
    mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul,
    macdonaldD_one_modifiedMacdonald_repr]
  ring

theorem macdonaldPi_elementary_one_residual_repr_of_contains {n : ℕ} (hn : 0 < n)
    (μ : Nat.Partition n) (ν : Nat.Partition (n + 1))
    (hμν : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν) :
    modifiedMacdonaldGlobalBasis.repr
      (macdonaldPi (elementary RationalFunction 1 * modifiedMacdonald μ) -
        (elementary RationalFunction 1 * macdonaldPi (modifiedMacdonald μ) +
          macdonaldD 1 (macdonaldPi (modifiedMacdonald μ)))) ⟨n + 1, ν⟩ = 0 := by
  rw [macdonaldPi_elementary_one_residual_repr, partitionPi_oneBox hn μ ν hμν,
    sub_self, zero_mul]


end LeanSF.CoefficientField

end

/-! ## ModifiedMacdonaldPiIntertwining -/

section

/-! The actual one-box containment yields Pi/e1/D1 intertwining on the
augmentation ideal and the original scaled degree-one Theta bridge. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem modifiedMacdonaldGlobalBasis_repr_homogeneous (n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) (μ : Nat.Partition n) :
    modifiedMacdonaldGlobalBasis.repr f.val ⟨n, μ⟩ = (modifiedMacdonaldBasis n).repr f μ := by
  classical
  have h : (modifiedMacdonaldGlobalBasis.coord ⟨n, μ⟩).comp (homogeneousSubmodule RationalFunction n).subtype =
      (modifiedMacdonaldBasis n).coord μ := by
    apply (modifiedMacdonaldBasis n).ext
    intro ν
    change modifiedMacdonaldGlobalBasis.repr (modifiedMacdonaldBasis n ν).val ⟨n, μ⟩ =
      (modifiedMacdonaldBasis n).repr (modifiedMacdonaldBasis n ν) μ
    change modifiedMacdonaldGlobalBasis.repr (modifiedMacdonald ν) ⟨n, μ⟩ = _
    rw [← modifiedMacdonaldGlobalBasis_apply n ν, Module.Basis.repr_self,
      Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    have he : (⟨n, ν⟩ : Σ d, Nat.Partition d) = ⟨n, μ⟩ ↔ ν = μ := by
      constructor
      · intro h
        exact eq_of_heq (Sigma.mk.inj h).2
      · intro h
        subst ν
        rfl
    simp only [he]
  exact DFunLike.congr_fun h f

theorem modifiedMacdonaldGlobalBasis_repr_homogeneous_of_ne (n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) (μ : Σ d, Nat.Partition d) (hμ : μ.1 ≠ n) :
    modifiedMacdonaldGlobalBasis.repr f.val μ = 0 := by
  classical
  have h : (modifiedMacdonaldGlobalBasis.coord μ).comp (homogeneousSubmodule RationalFunction n).subtype = 0 := by
    apply (modifiedMacdonaldBasis n).ext
    intro ν
    change modifiedMacdonaldGlobalBasis.repr (modifiedMacdonald ν) μ = 0
    rw [← modifiedMacdonaldGlobalBasis_apply n ν, Module.Basis.repr_self, Finsupp.single_apply]
    have he : (⟨n, ν⟩ : Σ d, Nat.Partition d) ≠ μ :=
      fun hh => hμ (congrArg Sigma.fst hh).symm
    rw [ite_eq_right he]
  exact DFunLike.congr_fun h f

theorem modifiedMacdonald_elementary_one_support (n : ℕ)
    (μ : Nat.Partition n) (ν : Nat.Partition (n + 1))
    (hcoef : modifiedMacdonaldGlobalBasis.repr
      (elementary RationalFunction 1 * modifiedMacdonald μ) ⟨n + 1, ν⟩ ≠ 0) :
    YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν := by
  apply modifiedMacdonald_elementary_one_homogeneous_support n μ ν
  rw [← modifiedMacdonaldGlobalBasis_repr_homogeneous]
  exact hcoef

theorem macdonaldPi_elementary_one_modifiedMacdonald {n : ℕ} (hn : 0 < n) (μ : Nat.Partition n) :
    macdonaldPi (elementary RationalFunction 1 * modifiedMacdonald μ) =
      elementary RationalFunction 1 * macdonaldPi (modifiedMacdonald μ) +
        macdonaldD 1 (macdonaldPi (modifiedMacdonald μ)) := by
  classical
  apply sub_eq_zero.mp
  apply modifiedMacdonaldGlobalBasis.repr.injective
  ext ν
  rw [map_zero, Finsupp.zero_apply, macdonaldPi_elementary_one_residual_repr]
  by_cases hd : ν.1 = n + 1
  · rcases ν with ⟨d, ν⟩
    dsimp only at hd
    subst d
    by_cases hc : modifiedMacdonaldGlobalBasis.repr
        (elementary RationalFunction 1 * modifiedMacdonald μ) ⟨n + 1, ν⟩ = 0
    · rw [hc, mul_zero]
    · rw [partitionPi_oneBox hn μ ν (modifiedMacdonald_elementary_one_support n μ ν hc), sub_self, zero_mul]
  · have hz := modifiedMacdonaldGlobalBasis_repr_homogeneous_of_ne (n + 1)
      (homogeneousElementaryOneMultiply n (modifiedMacdonaldBasis n μ)) ν hd
    rw [homogeneousElementaryOneMultiply_coe] at hz
    change modifiedMacdonaldGlobalBasis.repr
      (elementary RationalFunction 1 * modifiedMacdonald μ) ν = 0 at hz
    rw [hz, mul_zero]

theorem macdonaldPi_elementary_one_intertwining (f : Symmetric)
    (hf : zeroAlphabet RationalFunction f = 0) :
    macdonaldPi (elementary RationalFunction 1 * f) =
      elementary RationalFunction 1 * macdonaldPi f + macdonaldD 1 (macdonaldPi f) := by
  classical
  let E := LinearMap.mulLeft RationalFunction (elementary RationalFunction 1)
  let A : Module.End RationalFunction Symmetric :=
    macdonaldPi.toLinearMap.comp E - (E + macdonaldD 1).comp macdonaldPi.toLinearMap
  have hA : A = (zeroAlphabet RationalFunction).toLinearMap.smulRight (A 1) := by
    apply modifiedMacdonaldGlobalBasis.ext
    rintro ⟨n, μ⟩
    change A (modifiedMacdonaldGlobalBasis ⟨n, μ⟩) =
      zeroAlphabet RationalFunction (modifiedMacdonaldGlobalBasis ⟨n, μ⟩) • A 1
    rw [modifiedMacdonaldGlobalBasis_apply, zeroAlphabet_modifiedMacdonald]
    by_cases hn : n = 0
    · subst n
      rw [modifiedMacdonald_zero, ite_eq_left rfl, one_smul]
    · rw [ite_eq_right hn, zero_smul]
      change macdonaldPi (elementary RationalFunction 1 * modifiedMacdonald μ) -
        (elementary RationalFunction 1 * macdonaldPi (modifiedMacdonald μ) +
          macdonaldD 1 (macdonaldPi (modifiedMacdonald μ))) = 0
      exact sub_eq_zero.mpr (macdonaldPi_elementary_one_modifiedMacdonald (Nat.pos_of_ne_zero hn) μ)
  have hz := DFunLike.congr_fun hA f
  change A f = zeroAlphabet RationalFunction f • A 1 at hz
  rw [hf, zero_smul] at hz
  change macdonaldPi (elementary RationalFunction 1 * f) -
    (elementary RationalFunction 1 * macdonaldPi f + macdonaldD 1 (macdonaldPi f)) = 0 at hz
  exact sub_eq_zero.mp hz

theorem scaled_thetaElementary_one (f : Symmetric) (hf : zeroAlphabet RationalFunction f = 0) :
    M • thetaElementary 1 f = elementary RationalFunction 1 * f + macdonaldD 1 f := by
  exact ((ThetaBridgeReductions.theta_one_iff_pi_intertwining).mpr
    (fun g hg => macdonaldPi_elementary_one_intertwining g hg)) f hf

end LeanSF.CoefficientField

end

