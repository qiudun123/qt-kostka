module

public import SymmetricFunctions.ParameterDualMacdonaldFirstRow
public import Mathlib.Data.Finset.Preimage
import all SymmetricFunctions.ParameterDualMacdonaldFirstRow
import all SymmetricFunctions.ModifiedMacdonaldColumnShift
import all Mathlib.RingTheory.OreLocalization.Basic

/-! Actual deletion, highest-variable coefficients, and unconditional one-box containment
for the original modified Macdonald basis, proved by finite full columns and source-size induction. -/

public section

namespace LeanSF.CoefficientField

open SymmetricFunction FiniteKernel
open scoped Matrix

def columnSuccessorEmbedding : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  Function.Embedding.prodMap (Function.Embedding.refl ℕ) ⟨Nat.succ, Nat.succ_injective⟩

noncomputable def diagramRemoveColumn (D : YoungDiagram) : YoungDiagram where
  cells := D.cells.preimage columnSuccessorEmbedding columnSuccessorEmbedding.injective.injOn
  isLowerSet := by
    intro a b hba ha
    simp only [Finset.mem_coe, Finset.mem_preimage] at ha ⊢
    change (a.1, a.2 + 1) ∈ D.cells at ha
    change (b.1, b.2 + 1) ∈ D.cells
    exact D.isLowerSet (show (b.1, b.2 + 1) ≤ (a.1, a.2 + 1) from
      ⟨hba.1, Nat.add_le_add_right hba.2 1⟩)
      ha

theorem diagramRemoveColumn_mem (D : YoungDiagram) (i j : ℕ) :
    (i, j) ∈ diagramRemoveColumn D ↔ (i, j + 1) ∈ D := by
  rw [← YoungDiagram.mem_cells, ← YoungDiagram.mem_cells]
  change (i, j) ∈ D.cells.preimage columnSuccessorEmbedding columnSuccessorEmbedding.injective.injOn ↔ _
  rw [Finset.mem_preimage]
  rfl

theorem diagramRemoveColumn_row (D : YoungDiagram) (i : ℕ) :
    (diagramRemoveColumn D).rowLen i = D.rowLen i - 1 := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, diagramRemoveColumn_mem, YoungDiagram.mem_iff_lt_rowLen]
  omega

theorem diagramRemoveColumn_length (D : YoungDiagram) :
    (diagramRemoveColumn D).colLen 0 = D.colLen 1 := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← YoungDiagram.mem_iff_lt_colLen, diagramRemoveColumn_mem, YoungDiagram.mem_iff_lt_colLen]

theorem diagramRemoveColumn_card (D : YoungDiagram) :
    (diagramRemoveColumn D).card + D.colLen 0 = D.card := by
  classical
  have hrange (c : ℕ × ℕ) :
      c ∈ Set.range (fun d : ℕ × ℕ => (d.1, d.2 + 1)) ↔ c.2 ≠ 0 := by
    constructor
    · rintro ⟨d, rfl⟩
      exact Nat.succ_ne_zero _
    · intro h
      refine ⟨(c.1, c.2 - 1), ?_⟩
      apply Prod.ext
      · rfl
      · change c.2 - 1 + 1 = c.2
        omega
  change (D.cells.preimage columnSuccessorEmbedding columnSuccessorEmbedding.injective.injOn).card +
    D.colLen 0 = D.cells.card
  rw [Finset.card_preimage, YoungDiagram.colLen_eq_card]
  change (D.cells.filter (fun c => c ∈ Set.range (fun d : ℕ × ℕ => (d.1, d.2 + 1)))).card +
    (D.cells.filter (fun c => c.2 = 0)).card = _
  simp only [hrange]
  rw [add_comm]
  exact Finset.card_filter_add_card_filter_not (s := D.cells) (fun c => c.2 = 0)

theorem diagramRemoveColumn_mono {D E : YoungDiagram} (h : D ≤ E) :
    diagramRemoveColumn D ≤ diagramRemoveColumn E := by
  intro c hc
  rcases c with ⟨i, j⟩
  exact (diagramRemoveColumn_mem E i j).mpr (h ((diagramRemoveColumn_mem D i j).mp hc))

noncomputable def partitionColumnRemove (N n : ℕ) (μ : Nat.Partition (n + N))
    (hμ : partitionLength μ = N) : Nat.Partition n :=
  (diagramRemoveColumn (YoungDiagram.ofPartition μ)).toPartition
    (by
      have h := diagramRemoveColumn_card (YoungDiagram.ofPartition μ)
      change _ + partitionLength μ = (YoungDiagram.ofPartition μ).card at h
      rw [hμ, YoungDiagram.card_ofPartition] at h
      omega)

theorem partitionColumnRemove_diagram (N n : ℕ) (μ : Nat.Partition (n + N))
    (hμ : partitionLength μ = N) :
    YoungDiagram.ofPartition (partitionColumnRemove N n μ hμ) =
      diagramRemoveColumn (YoungDiagram.ofPartition μ) := by
  exact YoungDiagram.ofPartition_toPartition _

theorem partitionColumnRemove_length (N n : ℕ) (μ : Nat.Partition (n + N))
    (hμ : partitionLength μ = N) : partitionLength (partitionColumnRemove N n μ hμ) ≤ N := by
  rw [partitionLength, partitionColumnRemove_diagram, diagramRemoveColumn_length]
  exact ((YoungDiagram.ofPartition μ).colLen_anti 0 1 (by omega)).trans hμ.le

theorem partitionColumnRemove_row (N n : ℕ) (μ : Nat.Partition (n + N))
    (hμ : partitionLength μ = N) (i : ℕ) :
    partitionPaddedRow (partitionColumnRemove N n μ hμ) i = partitionPaddedRow μ i - 1 := by
  rw [partitionPaddedRow, partitionColumnRemove_diagram, diagramRemoveColumn_row]
  rfl

theorem partitionColumnShift_remove (N n : ℕ) (μ : Nat.Partition (n + N))
    (hμ : partitionLength μ = N) :
    partitionColumnShift N (partitionColumnRemove N n μ hμ) (partitionColumnRemove_length N n μ hμ) = μ := by
  apply partitionPaddedRow_injective _ μ
    (by rw [partitionColumnShift_length]) (by rw [hμ])
  intro i
  rw [partitionColumnShift_row, partitionColumnRemove_row]
  have hi : i.val < partitionLength μ := by simpa only [hμ] using i.isLt
  have hpos : 0 < partitionPaddedRow μ i := partitionRow_pos μ ⟨i, hi⟩
  omega

theorem partitionFirstRowInsert_remove (N n : ℕ) (μ : Nat.Partition (n + N))
    (hμ : partitionLength μ.conjugate = N) :
    partitionFirstRowInsert N (partitionColumnRemove N n μ.conjugate hμ).conjugate
      (by simpa only [Nat.Partition.conjugate_conjugate] using partitionColumnRemove_length N n μ.conjugate hμ) = μ := by
  unfold partitionFirstRowInsert
  simp only [Nat.Partition.conjugate_conjugate, partitionColumnShift_remove]


theorem orientedParameterDualMacdonald_perp_complete_above (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition (n + N)) (hμ : partitionLength μ.conjugate < N) :
    perp RationalFunction (complete RationalFunction N)
      (orientedParameterDualMacdonaldBasis i (n + N) μ).val = 0 := by
  classical
  let g : homogeneousSubmodule RationalFunction n :=
    ⟨perp RationalFunction (complete RationalFunction N)
        (orientedParameterDualMacdonaldBasis i (n + N) μ).val,
      by
        change IsHomogeneous (perp RationalFunction (complete RationalFunction N)
          (orientedParameterDualMacdonaldBasis i (n + N) μ).val) n
        simpa only [Nat.add_sub_cancel] using (perp_isHomogeneous RationalFunction
          (complete_isHomogeneous RationalFunction N)
          (orientedParameterDualMacdonaldBasis i (n + N) μ).property)⟩
  have hg : g = 0 := by
    apply (orientedParameterDualMacdonaldBasis i n).repr.injective
    ext ν
    rw [map_zero, Finsupp.zero_apply]
    have hp : hallForm RationalFunction
        (omega RationalFunction (orientedParameterDualMacdonaldBasis i.rev n ν.conjugate).val) g.val = 0 := by
      let fν := homogeneousColumnMultiply N n (orientedParameterDualMacdonaldBasis i.rev n ν.conjugate)
      have hk : homogeneousPolynomialSpecialize RationalFunction (partitionLength μ.conjugate) (n + N) fν = 0 := by
        change (specialize RationalFunction (partitionLength μ.conjugate)
          ((orientedParameterDualMacdonaldBasis i.rev n ν.conjugate).val * elementary RationalFunction N)).val = 0
        rw [map_mul, specialize_elementary_above RationalFunction hμ, mul_zero]
        rfl
      have hz := hallForm_orientedParameterDualMacdonald_specialize_kernel i
        (partitionLength μ.conjugate) (n + N) μ le_rfl fν hk
      change hallForm RationalFunction
        (omega RationalFunction (orientedParameterDualMacdonaldBasis i.rev n ν.conjugate).val)
        (perp RationalFunction (complete RationalFunction N)
          (orientedParameterDualMacdonaldBasis i (n + N) μ).val) = 0
      rw [← perp_adjoint]
      calc
        hallForm RationalFunction
            (complete RationalFunction N *
              omega RationalFunction (orientedParameterDualMacdonaldBasis i.rev n ν.conjugate).val)
            (orientedParameterDualMacdonaldBasis i (n + N) μ).val =
          hallForm RationalFunction (omega RationalFunction fν.val)
            (orientedParameterDualMacdonaldBasis i (n + N) μ).val := by
              apply congrArg (fun f : Symmetric => hallForm RationalFunction f
                (orientedParameterDualMacdonaldBasis i (n + N) μ).val)
              change complete RationalFunction N *
                omega RationalFunction (orientedParameterDualMacdonaldBasis i.rev n ν.conjugate).val =
                omega RationalFunction
                  ((orientedParameterDualMacdonaldBasis i.rev n ν.conjugate).val * elementary RationalFunction N)
              rw [map_mul, omega_elementary, mul_comm]
        _ = 0 := (hallForm_omega_adjoint RationalFunction _ _).trans hz
    rw [hallForm_orientedParameterDualMacdonald_repr] at hp
    exact (mul_eq_zero.mp hp).resolve_left (orientedMacdonaldStarNorm_ne_zero i n ν)
  exact congrArg Subtype.val hg

theorem orientedParameterDualMacdonald_addOne_coeff_above (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) (N : ℕ) (hμ : partitionLength μ.conjugate < N) :
    (addOneAlphabet RationalFunction (orientedParameterDualMacdonaldBasis i n μ).val).coeff N = 0 := by
  rw [← perp_complete_eq_addOneCoefficient]
  by_cases hn : n < N
  · exact perp_eq_zero_of_degree_lt RationalFunction
      (complete_isHomogeneous RationalFunction N) (orientedParameterDualMacdonaldBasis i n μ).property hn
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    have hdeg : n = m + N := by omega
    clear hm
    subst n
    exact orientedParameterDualMacdonald_perp_complete_above i N m μ hμ


theorem completeBasis_repr_homogeneousOmega_eq_elementary (n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) (μ : Nat.Partition n) :
    (completeBasis RationalFunction n).repr (homogeneousOmega RationalFunction n f) μ =
      (elementaryBasis RationalFunction n).repr f μ := by
  rw [completeBasis_repr_eq_coeff, elementaryBasis_repr_eq_coeff]
  change (omega RationalFunction (omega RationalFunction f.val)).coeff (partitionExponent μ) = _
  rw [omega_apply_apply]

theorem orientedParameterDualMacdonald_elementary_support (i : Fin 2) (n : ℕ)
    (μ ν : Nat.Partition n)
    (hν : (elementaryBasis RationalFunction n).repr (orientedParameterDualMacdonaldBasis i n μ) ν ≠ 0) :
    partitionDominanceLE μ.conjugate ν := by
  apply orientedParameterDualMacdonald_omega_complete_support i n μ ν
  rwa [completeBasis_repr_homogeneousOmega_eq_elementary]

theorem orientedParameterDualMacdonald_elementary_leading_ne_zero (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) :
    (elementaryBasis RationalFunction n).repr (orientedParameterDualMacdonaldBasis i n μ) μ.conjugate ≠ 0 := by
  rw [← completeBasis_repr_homogeneousOmega_eq_elementary]
  fin_cases i
  · change (completeBasis RationalFunction n).repr
      (homogeneousOmega RationalFunction n (orientedParameterDualMacdonaldBasis 0 n μ)) μ.conjugate ≠ 0
    rw [orientedParameterDualMacdonaldBasis_zero, homogeneousOmega_parameterDualMacdonaldBasis]
    exact D0_eigenvector_tParameterComplete_leading_ne_zero n μ (modifiedMacdonaldBasis n μ)
      (modifiedMacdonald_eigenvalue μ) ((modifiedMacdonaldBasis n).ne_zero μ)
  · change (completeBasis RationalFunction n).repr
      (homogeneousOmega RationalFunction n (orientedParameterDualMacdonaldBasis 1 n μ)) μ.conjugate ≠ 0
    rw [orientedParameterDualMacdonaldBasis_one_apply, homogeneousOmega_parameterDualMacdonaldBasis]
    exact D0_eigenvector_parameterComplete_leading_ne_zero n μ.conjugate
      (modifiedMacdonaldBasis n μ.conjugate) (modifiedMacdonald_eigenvalue μ.conjugate)
      ((modifiedMacdonaldBasis n).ne_zero μ.conjugate)

theorem orientedParameterDualMacdonald_firstRow_flag (i : Fin 2) (n N : ℕ)
    (f : homogeneousSubmodule RationalFunction n) :
    (∀ μ, (orientedParameterDualMacdonaldBasis i n).repr f μ ≠ 0 → partitionLength μ.conjugate ≤ N) ↔
      (∀ ν, (elementaryBasis RationalFunction n).repr f ν ≠ 0 → partitionLength ν ≤ N) := by
  with_unfolding_all
    classical
    let : PartialOrder (Nat.Partition n) := partitionDominanceOrder n
    let b := (orientedParameterDualMacdonaldBasis i n).reindex (partitionConjugateEquiv n)
    have hb : ∀ μ ν, (elementaryBasis RationalFunction n).repr (b ν) μ ≠ 0 → ν ≤ μ := by
      intro μ ν hν
      rw [show b ν = orientedParameterDualMacdonaldBasis i n ν.conjugate from
        Module.Basis.reindex_apply _ _ _,] at hν
      change partitionDominanceLE ν μ
      simpa only [Nat.Partition.conjugate_conjugate] using
        orientedParameterDualMacdonald_elementary_support i n ν.conjugate μ hν
    have hd : ∀ μ, IsUnit ((elementaryBasis RationalFunction n).repr (b μ) μ) := by
      intro μ
      apply isUnit_iff_ne_zero.mpr
      rw [show b μ = orientedParameterDualMacdonaldBasis i n μ.conjugate from
        Module.Basis.reindex_apply _ _ _]
      simpa only [Nat.Partition.conjugate_conjugate] using
        orientedParameterDualMacdonald_elementary_leading_ne_zero i n μ.conjugate
    have hh := basis_upper_support_iff b (elementaryBasis RationalFunction n) hb hd
      {μ | partitionLength μ ≤ N}
      (fun μ ν hμ hμν => (partitionDominanceLE_length μ ν hμν).trans hμ) f
    have hr (μ : Nat.Partition n) : b.repr f μ =
        (orientedParameterDualMacdonaldBasis i n).repr f μ.conjugate := by
      exact Module.Basis.repr_reindex_apply _ _ _ μ
    constructor
    · intro h
      apply hh.mp
      intro μ hμ
      have hx := h μ.conjugate (by rwa [hr] at hμ)
      change partitionLength μ ≤ N
      simpa only [Nat.Partition.conjugate_conjugate] using hx
    · intro h μ hμ
      apply hh.mpr h μ.conjugate
      rw [hr, Nat.Partition.conjugate_conjugate]
      exact hμ

theorem partitionExponent_sum {n : ℕ} (μ : Nat.Partition n) :
    (partitionExponent μ).sum (fun _ e => e) = partitionLength μ := by
  change (partitionExponent μ).sum (fun _ => id) = partitionLength μ
  rw [← Finsupp.card_toMultiset, partitionExponent, Multiset.toFinsupp_toMultiset,
    Multiset.card_map, partitionLength_eq_card]

theorem homogeneous_totalDegree_le_iff_elementary_length (n N : ℕ)
    (f : homogeneousSubmodule RationalFunction n) :
    f.val.totalDegree ≤ N ↔
      ∀ μ, (elementaryBasis RationalFunction n).repr f μ ≠ 0 → partitionLength μ ≤ N := by
  constructor
  · intro h μ hμ
    rw [elementaryBasis_repr_eq_coeff] at hμ
    have hd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hμ)
    rw [partitionExponent_sum] at hd
    exact hd.trans h
  · intro h
    apply Finset.sup_le
    intro d hd
    have hc := MvPolynomial.mem_support_iff.mp hd
    let μ := partitionOfExponent d (f.property hc)
    have he : partitionExponent μ = d := partitionExponent_partitionOfExponent d (f.property hc)
    have hμ : (elementaryBasis RationalFunction n).repr f μ ≠ 0 := by
      rw [elementaryBasis_repr_eq_coeff, he]
      exact hc
    change d.sum (fun _ e => e) ≤ N
    rw [← he, partitionExponent_sum]
    exact h μ hμ

theorem orientedParameterDualMacdonald_totalDegree_le (i : Fin 2) (n : ℕ) (μ : Nat.Partition n) :
    (orientedParameterDualMacdonaldBasis i n μ).val.totalDegree ≤ partitionLength μ.conjugate := by
  apply (homogeneous_totalDegree_le_iff_elementary_length n _ _).mpr
  intro ν hν
  exact partitionDominanceLE_length μ.conjugate ν (orientedParameterDualMacdonald_elementary_support i n μ ν hν)

@[expose] noncomputable def homogeneousElementaryOneMultiply (n : ℕ) :
    homogeneousSubmodule RationalFunction n →ₗ[RationalFunction] homogeneousSubmodule RationalFunction (n + 1) where
  toFun f := ⟨elementary RationalFunction 1 * f.val,
    by
      change MvPolynomial.IsWeightedHomogeneous Nat.succ (elementary RationalFunction 1 * f.val) (n + 1)
      simpa only [Nat.add_comm] using (elementary_isHomogeneous RationalFunction 1).mul f.property⟩
  map_add' f g := Subtype.ext (mul_add _ _ _)
  map_smul' c f := Subtype.ext (mul_smul_comm _ _ _)

theorem homogeneousElementaryOneMultiply_coe (n : ℕ) (f : homogeneousSubmodule RationalFunction n) :
    (homogeneousElementaryOneMultiply n f).val = elementary RationalFunction 1 * f.val := rfl

theorem orientedParameterDualMacdonald_elementary_one_firstRow_bound (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) (ν : Nat.Partition (n + 1))
    (hν : (orientedParameterDualMacdonaldBasis i (n + 1)).repr
      (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis i n μ)) ν ≠ 0) :
    partitionLength ν.conjugate ≤ partitionLength μ.conjugate + 1 := by
  apply (orientedParameterDualMacdonald_firstRow_flag i (n + 1) _ _).mpr _ ν hν
  apply (homogeneous_totalDegree_le_iff_elementary_length (n + 1) _ _).mp
  rw [homogeneousElementaryOneMultiply_coe]
  have he : (elementary RationalFunction 1).totalDegree = 1 := MvPolynomial.totalDegree_X 0
  have h := (MvPolynomial.totalDegree_mul (elementary RationalFunction 1)
    (orientedParameterDualMacdonaldBasis i n μ).val).trans
      (Nat.add_le_add_left (orientedParameterDualMacdonald_totalDegree_le i n μ) _)
  rw [he] at h
  omega


theorem parameterDualHomogeneous_modifiedMacdonaldBasis (i : Fin 2) (n : ℕ) (μ : Nat.Partition n) :
    parameterDualHomogeneous i n (modifiedMacdonaldBasis n μ) = parameterDualMacdonaldBasis i n μ := by
  apply Subtype.ext
  rw [parameterDualHomogeneous_coe, parameterDualMacdonaldBasis_coe]
  rfl

theorem parameterDualMacdonaldBasis_repr_dualHomogeneous (i : Fin 2) (n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) (μ : Nat.Partition n) :
    (parameterDualMacdonaldBasis i n).repr (parameterDualHomogeneous i n f) μ =
      (modifiedMacdonaldBasis n).repr f μ := by
  have h : (parameterDualMacdonaldBasis i n).repr.toLinearMap.comp
      (parameterDualHomogeneous i n).toLinearMap = (modifiedMacdonaldBasis n).repr.toLinearMap := by
    apply (modifiedMacdonaldBasis n).ext
    intro ν
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, parameterDualHomogeneous_modifiedMacdonaldBasis,
      Module.Basis.repr_self]
  exact congrArg (fun a : Nat.Partition n →₀ RationalFunction => a μ) (DFunLike.congr_fun h f)

theorem parameterCompleteCoordinates_elementary_one (i : Fin 2) :
    parameterCompleteCoordinates i (elementary RationalFunction 1) =
      (1 - parameter i) • elementary RationalFunction 1 := by
  rw [← powerSum_one, parameterCompleteCoordinates_apply, oneMinusParameter_powerSum,
    map_smul, omega_powerSum]
  rw [show ((1 : ℕ+) : ℕ) = 1 from rfl]
  simp only [pow_one, Nat.sub_self, pow_zero, one_smul]

theorem parameterDualHomogeneous_elementary_one (i : Fin 2) (n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) :
    parameterDualHomogeneous i (n + 1) (homogeneousElementaryOneMultiply n f) =
      (1 - parameter i.rev) • homogeneousElementaryOneMultiply n (parameterDualHomogeneous i n f) := by
  apply Subtype.ext
  rw [parameterDualHomogeneous_coe, homogeneousElementaryOneMultiply_coe,
    map_mul, parameterCompleteCoordinates_elementary_one]
  simp only [Submodule.coe_smul, homogeneousElementaryOneMultiply_coe, parameterDualHomogeneous_coe]
  exact smul_mul_assoc _ _ _

theorem parameterDualMacdonald_elementary_one_repr_scaled (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) (ν : Nat.Partition (n + 1)) :
    (1 - parameter i.rev) * (parameterDualMacdonaldBasis i (n + 1)).repr
        (homogeneousElementaryOneMultiply n (parameterDualMacdonaldBasis i n μ)) ν =
      (modifiedMacdonaldBasis (n + 1)).repr
        (homogeneousElementaryOneMultiply n (modifiedMacdonaldBasis n μ)) ν := by
  have h := congrArg (fun f : homogeneousSubmodule RationalFunction (n + 1) =>
      (parameterDualMacdonaldBasis i (n + 1)).repr f ν)
    (parameterDualHomogeneous_elementary_one i n (modifiedMacdonaldBasis n μ))
  rw [parameterDualMacdonaldBasis_repr_dualHomogeneous, map_smul, Finsupp.smul_apply,
    smul_eq_mul, parameterDualHomogeneous_modifiedMacdonaldBasis] at h
  exact h.symm

theorem parameterDualMacdonald_elementary_one_repr_ne_zero_iff (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) (ν : Nat.Partition (n + 1)) :
    (parameterDualMacdonaldBasis i (n + 1)).repr
        (homogeneousElementaryOneMultiply n (parameterDualMacdonaldBasis i n μ)) ν ≠ 0 ↔
      (modifiedMacdonaldBasis (n + 1)).repr
        (homogeneousElementaryOneMultiply n (modifiedMacdonaldBasis n μ)) ν ≠ 0 := by
  rw [← parameterDualMacdonald_elementary_one_repr_scaled i n μ ν, mul_ne_zero_iff]
  have h : 1 - parameter i.rev ≠ 0 := by
    simpa only [pow_one] using one_sub_parameter_pow_ne_zero i.rev 1 (by omega)
  exact (and_iff_right h).symm

theorem orientedParameterDualMacdonaldBasis_one_repr (n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) (μ : Nat.Partition n) :
    (orientedParameterDualMacdonaldBasis 1 n).repr f μ =
      (parameterDualMacdonaldBasis 1 n).repr f μ.conjugate := by
  with_unfolding_all
    rw [orientedParameterDualMacdonaldBasis, ite_eq_right (show (1 : Fin 2) ≠ 0 from by decide),
      Module.Basis.repr_reindex_apply, partitionConjugateEquiv_symm_apply]

theorem orientedParameterDualMacdonald_elementary_one_conjugate_ne_zero_iff (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) (ν : Nat.Partition (n + 1)) :
    (orientedParameterDualMacdonaldBasis i (n + 1)).repr
        (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis i n μ)) ν ≠ 0 ↔
      (orientedParameterDualMacdonaldBasis i.rev (n + 1)).repr
        (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis i.rev n μ.conjugate)) ν.conjugate ≠ 0 := by
  fin_cases i
  · change (orientedParameterDualMacdonaldBasis 0 (n + 1)).repr
        (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis 0 n μ)) ν ≠ 0 ↔
      (orientedParameterDualMacdonaldBasis 1 (n + 1)).repr
        (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis 1 n μ.conjugate)) ν.conjugate ≠ 0
    rw [orientedParameterDualMacdonaldBasis_zero, orientedParameterDualMacdonaldBasis_zero,
      orientedParameterDualMacdonaldBasis_one_repr, orientedParameterDualMacdonaldBasis_one_apply,
      Nat.Partition.conjugate_conjugate, Nat.Partition.conjugate_conjugate]
    exact (parameterDualMacdonald_elementary_one_repr_ne_zero_iff 0 n μ ν).trans
      (parameterDualMacdonald_elementary_one_repr_ne_zero_iff 1 n μ ν).symm
  · change (orientedParameterDualMacdonaldBasis 1 (n + 1)).repr
        (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis 1 n μ)) ν ≠ 0 ↔
      (orientedParameterDualMacdonaldBasis 0 (n + 1)).repr
        (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis 0 n μ.conjugate)) ν.conjugate ≠ 0
    rw [orientedParameterDualMacdonaldBasis_zero, orientedParameterDualMacdonaldBasis_zero,
      orientedParameterDualMacdonaldBasis_one_repr, orientedParameterDualMacdonaldBasis_one_apply]
    exact (parameterDualMacdonald_elementary_one_repr_ne_zero_iff 1 n μ.conjugate ν.conjugate).trans
      (parameterDualMacdonald_elementary_one_repr_ne_zero_iff 0 n μ.conjugate ν.conjugate).symm

theorem orientedParameterDualMacdonald_elementary_one_length_upper (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) (ν : Nat.Partition (n + 1))
    (hν : (orientedParameterDualMacdonaldBasis i (n + 1)).repr
      (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis i n μ)) ν ≠ 0) :
    partitionLength ν ≤ partitionLength μ + 1 := by
  have h := orientedParameterDualMacdonald_elementary_one_firstRow_bound i.rev n μ.conjugate ν.conjugate
    ((orientedParameterDualMacdonald_elementary_one_conjugate_ne_zero_iff i n μ ν).mp hν)
  simpa only [Nat.Partition.conjugate_conjugate] using h


theorem basis_specialization_repr {ι R V W : Type*} [Semiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (p : ι → Prop) (b : Module.Basis ι R V) (c : Module.Basis {j : ι // p j} R W)
    (S : V →ₗ[R] W) (hshort : ∀ j : {j : ι // p j}, S (b j.val) = c j)
    (hlong : ∀ j, ¬p j → S (b j) = 0) (v : V) (j : {j : ι // p j}) :
    c.repr (S v) j = b.repr v j.val := by
  classical
  have h : (c.coord j).comp S = b.coord j.val := by
    apply b.ext
    intro k
    change c.repr (S (b k)) j = b.repr (b k) j.val
    by_cases hk : p k
    · rw [hshort ⟨k, hk⟩]
      simp only [Module.Basis.repr_self, Finsupp.single_apply, Subtype.ext_iff]
    · rw [hlong k hk, map_zero, Finsupp.zero_apply, Module.Basis.repr_self, Finsupp.single_apply]
      have hkj : k ≠ j.val := fun he => hk (he ▸ j.property)
      simp only [hkj, ite_false]
  exact DFunLike.congr_fun h v

noncomputable def finiteOrientedParameterDualMacdonaldBasis (i : Fin 2) (N n : ℕ) :
    Module.Basis {μ : Nat.Partition n // partitionLength μ ≤ N} RationalFunction
      (finiteHomogeneousSubmodule RationalFunction N n) :=
  if i = 0 then finiteParameterDualMacdonaldBasis N n else finiteConjugateParameterDualMacdonaldBasis N n

theorem finiteOrientedParameterDualMacdonaldBasis_apply (i : Fin 2) (N n : ℕ)
    (μ : {μ : Nat.Partition n // partitionLength μ ≤ N}) :
    finiteOrientedParameterDualMacdonaldBasis i N n μ =
      homogeneousSpecialize RationalFunction N n (orientedParameterDualMacdonaldBasis i n μ.val) := by
  fin_cases i
  · change finiteOrientedParameterDualMacdonaldBasis 0 N n μ =
      homogeneousSpecialize RationalFunction N n (orientedParameterDualMacdonaldBasis 0 n μ.val)
    simp only [finiteOrientedParameterDualMacdonaldBasis, ite_true,
      finiteParameterDualMacdonaldBasis_apply, orientedParameterDualMacdonaldBasis_zero]
  · change finiteOrientedParameterDualMacdonaldBasis 1 N n μ =
      homogeneousSpecialize RationalFunction N n (orientedParameterDualMacdonaldBasis 1 n μ.val)
    simp only [finiteOrientedParameterDualMacdonaldBasis, show (1 : Fin 2) ≠ 0 from by decide,
      ite_false, finiteConjugateParameterDualMacdonaldBasis_apply, orientedParameterDualMacdonaldBasis_one_apply]

theorem homogeneousSpecialize_orientedParameterDualMacdonald_repr (i : Fin 2) (N n : ℕ)
    (f : homogeneousSubmodule RationalFunction n)
    (μ : {μ : Nat.Partition n // partitionLength μ ≤ N}) :
    (finiteOrientedParameterDualMacdonaldBasis i N n).repr
        (homogeneousSpecialize RationalFunction N n f) μ =
      (orientedParameterDualMacdonaldBasis i n).repr f μ.val := by
  apply basis_specialization_repr (fun ν => partitionLength ν ≤ N)
    (orientedParameterDualMacdonaldBasis i n) (finiteOrientedParameterDualMacdonaldBasis i N n)
    (homogeneousSpecialize RationalFunction N n)
  · intro ν
    exact (finiteOrientedParameterDualMacdonaldBasis_apply i N n ν).symm
  · intro ν hν
    apply Subtype.ext
    apply Subtype.ext
    exact finite_orientedParameterDualMacdonald_eq_zero_of_length i N n ν (lt_of_not_ge hν)

theorem orientedParameterDualMacdonald_repr_eq_zero_of_specialize (i : Fin 2) (N n : ℕ)
    (f : homogeneousSubmodule RationalFunction n)
    (hf : homogeneousPolynomialSpecialize RationalFunction N n f = 0)
    (μ : Nat.Partition n) (hμ : partitionLength μ ≤ N) :
    (orientedParameterDualMacdonaldBasis i n).repr f μ = 0 := by
  have hz : homogeneousSpecialize RationalFunction N n f = 0 := Subtype.ext (Subtype.ext hf)
  rw [← homogeneousSpecialize_orientedParameterDualMacdonald_repr i N n f ⟨μ, hμ⟩,
    hz, map_zero, Finsupp.zero_apply]

theorem orientedParameterDualMacdonald_elementary_one_length_lower (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) (ν : Nat.Partition (n + 1))
    (hν : (orientedParameterDualMacdonaldBasis i (n + 1)).repr
      (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis i n μ)) ν ≠ 0) :
    partitionLength μ ≤ partitionLength ν := by
  by_contra hnot
  have hz : homogeneousPolynomialSpecialize RationalFunction (partitionLength ν) (n + 1)
      (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis i n μ)) = 0 := by
    change (specialize RationalFunction (partitionLength ν)
      (elementary RationalFunction 1 * (orientedParameterDualMacdonaldBasis i n μ).val)).val = 0
    rw [map_mul]
    change (specialize RationalFunction (partitionLength ν) (elementary RationalFunction 1)).val *
      homogeneousPolynomialSpecialize RationalFunction (partitionLength ν) n
        (orientedParameterDualMacdonaldBasis i n μ) = 0
    rw [finite_orientedParameterDualMacdonald_eq_zero_of_length i (partitionLength ν) n μ
      (lt_of_not_ge hnot), mul_zero]
  exact hν (orientedParameterDualMacdonald_repr_eq_zero_of_specialize i (partitionLength ν) (n + 1)
    _ hz ν le_rfl)

theorem orientedParameterDualMacdonald_elementary_one_length_cases (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) (ν : Nat.Partition (n + 1))
    (hν : (orientedParameterDualMacdonaldBasis i (n + 1)).repr
      (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis i n μ)) ν ≠ 0) :
    partitionLength ν = partitionLength μ ∨ partitionLength ν = partitionLength μ + 1 := by
  have hl := orientedParameterDualMacdonald_elementary_one_length_lower i n μ ν hν
  have hu := orientedParameterDualMacdonald_elementary_one_length_upper i n μ ν hν
  omega


@[expose] noncomputable def homogeneousElementaryOneMultiplyAt (n m : ℕ) (h : n + 1 = m) :
    homogeneousSubmodule RationalFunction n →ₗ[RationalFunction] homogeneousSubmodule RationalFunction m where
  toFun f := ⟨elementary RationalFunction 1 * f.val,
    by
      change MvPolynomial.IsWeightedHomogeneous Nat.succ (elementary RationalFunction 1 * f.val) m
      rw [← h]
      simpa only [Nat.add_comm] using (elementary_isHomogeneous RationalFunction 1).mul f.property⟩
  map_add' f g := Subtype.ext (mul_add _ _ _)
  map_smul' c f := Subtype.ext (mul_smul_comm _ _ _)

theorem homogeneousElementaryOneMultiplyAt_self (n : ℕ) :
    homogeneousElementaryOneMultiplyAt n (n + 1) rfl = homogeneousElementaryOneMultiply n := by
  apply LinearMap.ext
  intro f
  rfl

theorem homogeneousElementaryOneMultiplyAt_coe (n m : ℕ) (h : n + 1 = m)
    (f : homogeneousSubmodule RationalFunction n) :
    (homogeneousElementaryOneMultiplyAt n m h f).val = elementary RationalFunction 1 * f.val := rfl

theorem homogeneousPolynomialSpecialize_elementary_one (N n : ℕ)
    (f : homogeneousSubmodule RationalFunction n) :
    homogeneousPolynomialSpecialize RationalFunction N (n + 1) (homogeneousElementaryOneMultiply n f) =
      (specialize RationalFunction N (elementary RationalFunction 1)).val *
        homogeneousPolynomialSpecialize RationalFunction N n f := by
  change (specialize RationalFunction N (homogeneousElementaryOneMultiply n f).val).val = _
  rw [homogeneousElementaryOneMultiply_coe, map_mul]
  rfl

theorem homogeneousPolynomialSpecialize_elementary_oneAt (N n m : ℕ) (h : n + 1 = m)
    (f : homogeneousSubmodule RationalFunction n) :
    homogeneousPolynomialSpecialize RationalFunction N m (homogeneousElementaryOneMultiplyAt n m h f) =
      (specialize RationalFunction N (elementary RationalFunction 1)).val *
        homogeneousPolynomialSpecialize RationalFunction N n f := by
  subst m
  rw [homogeneousElementaryOneMultiplyAt_self]
  exact homogeneousPolynomialSpecialize_elementary_one N n f

theorem orientedParameterDualMacdonald_elementary_one_conjugateAt_ne_zero_iff (i : Fin 2)
    (n m : ℕ) (h : n + 1 = m) (μ : Nat.Partition n) (ν : Nat.Partition m) :
    (orientedParameterDualMacdonaldBasis i m).repr
        (homogeneousElementaryOneMultiplyAt n m h (orientedParameterDualMacdonaldBasis i n μ)) ν ≠ 0 ↔
      (orientedParameterDualMacdonaldBasis i.rev m).repr
        (homogeneousElementaryOneMultiplyAt n m h (orientedParameterDualMacdonaldBasis i.rev n μ.conjugate)) ν.conjugate ≠ 0 := by
  subst m
  rw [homogeneousElementaryOneMultiplyAt_self]
  exact orientedParameterDualMacdonald_elementary_one_conjugate_ne_zero_iff i n μ ν

theorem orientedParameterDualMacdonald_elementary_one_length_casesAt (i : Fin 2)
    (n m : ℕ) (h : n + 1 = m) (μ : Nat.Partition n) (ν : Nat.Partition m)
    (hν : (orientedParameterDualMacdonaldBasis i m).repr
      (homogeneousElementaryOneMultiplyAt n m h (orientedParameterDualMacdonaldBasis i n μ)) ν ≠ 0) :
    partitionLength ν = partitionLength μ ∨ partitionLength ν = partitionLength μ + 1 := by
  subst m
  rw [homogeneousElementaryOneMultiplyAt_self] at hν
  exact orientedParameterDualMacdonald_elementary_one_length_cases i n μ ν hν

theorem diagram_le_iff_rowLen (D E : YoungDiagram) : D ≤ E ↔ ∀ i, D.rowLen i ≤ E.rowLen i := by
  constructor
  · intro h i
    by_contra hn
    have hd : (i, E.rowLen i) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (lt_of_not_ge hn)
    have he := YoungDiagram.mem_iff_lt_rowLen.mp (h hd)
    exact (lt_irrefl _) he
  · intro h c hc
    rcases c with ⟨i, j⟩
    exact YoungDiagram.mem_iff_lt_rowLen.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le (h i))

theorem partitionColumnShift_mono (N : ℕ) {m n : ℕ} (μ : Nat.Partition m) (ν : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (hν : partitionLength ν ≤ N)
    (h : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν) :
    YoungDiagram.ofPartition (partitionColumnShift N μ hμ) ≤
      YoungDiagram.ofPartition (partitionColumnShift N ν hν) := by
  apply (diagram_le_iff_rowLen _ _).mpr
  intro i
  change partitionPaddedRow (partitionColumnShift N μ hμ) i ≤ partitionPaddedRow (partitionColumnShift N ν hν) i
  by_cases hi : i < N
  · rw [partitionColumnShift_row N μ hμ ⟨i, hi⟩, partitionColumnShift_row N ν hν ⟨i, hi⟩]
    exact Nat.add_le_add_right ((diagram_le_iff_rowLen _ _).mp h i) 1
  · rw [partitionPaddedRow_eq_zero _ (by rw [partitionColumnShift_length]; omega),
      partitionPaddedRow_eq_zero _ (by rw [partitionColumnShift_length]; omega)]


@[expose] noncomputable def homogeneousColumnMultiplyLinear (N n : ℕ) :
    homogeneousSubmodule RationalFunction n →ₗ[RationalFunction] homogeneousSubmodule RationalFunction (n + N) where
  toFun := homogeneousColumnMultiply N n
  map_add' f g := by
    apply Subtype.ext
    unfold homogeneousColumnMultiply
    exact add_mul f.val g.val (elementary RationalFunction N)
  map_smul' c f := by
    apply Subtype.ext
    unfold homogeneousColumnMultiply
    exact smul_mul_assoc c f.val (elementary RationalFunction N)

theorem homogeneousColumnMultiplyLinear_apply (N n : ℕ) (f : homogeneousSubmodule RationalFunction n) :
    homogeneousColumnMultiplyLinear N n f = homogeneousColumnMultiply N n f := rfl

theorem orientedParameterDualMacdonald_repr_of_polynomial_smul (i : Fin 2) (N n : ℕ)
    (f g : homogeneousSubmodule RationalFunction n) (c : RationalFunction)
    (hfg : homogeneousPolynomialSpecialize RationalFunction N n f =
      c • homogeneousPolynomialSpecialize RationalFunction N n g)
    (μ : Nat.Partition n) (hμ : partitionLength μ ≤ N) :
    (orientedParameterDualMacdonaldBasis i n).repr f μ =
      c * (orientedParameterDualMacdonaldBasis i n).repr g μ := by
  have hs : homogeneousSpecialize RationalFunction N n f =
      c • homogeneousSpecialize RationalFunction N n g := Subtype.ext (Subtype.ext hfg)
  rw [← homogeneousSpecialize_orientedParameterDualMacdonald_repr i N n f ⟨μ, hμ⟩,
    hs, map_smul, Finsupp.smul_apply, smul_eq_mul,
    homogeneousSpecialize_orientedParameterDualMacdonald_repr]

theorem orientedParameterDualMacdonald_column_coordinate (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition n) (hμ : partitionLength μ ≤ N) :
    ∃ c : RationalFunction, c ≠ 0 ∧ ∀ f : homogeneousSubmodule RationalFunction n,
      (orientedParameterDualMacdonaldBasis i (n + N)).repr (homogeneousColumnMultiply N n f)
          (partitionColumnShift N μ hμ) =
        c * (orientedParameterDualMacdonaldBasis i n).repr f μ := by
  classical
  obtain ⟨c, hc, he⟩ := finite_orientedParameterDualMacdonald_fullColumn i N n μ hμ
  have hlin : ((orientedParameterDualMacdonaldBasis i (n + N)).coord
        (partitionColumnShift N μ hμ)).comp (homogeneousColumnMultiplyLinear N n) =
      c • (orientedParameterDualMacdonaldBasis i n).coord μ := by
    apply (orientedParameterDualMacdonaldBasis i n).ext
    intro ν
    change (orientedParameterDualMacdonaldBasis i (n + N)).repr
        (homogeneousColumnMultiply N n (orientedParameterDualMacdonaldBasis i n ν))
          (partitionColumnShift N μ hμ) =
      c * (orientedParameterDualMacdonaldBasis i n).repr (orientedParameterDualMacdonaldBasis i n ν) μ
    by_cases hνμ : ν = μ
    · subst ν
      have hh := orientedParameterDualMacdonald_repr_of_polynomial_smul i N (n + N)
        (homogeneousColumnMultiply N n (orientedParameterDualMacdonaldBasis i n μ))
        (orientedParameterDualMacdonaldBasis i (n + N) (partitionColumnShift N μ hμ)) c
        (by rw [homogeneousColumnMultiply_polynomial]; exact he)
        (partitionColumnShift N μ hμ) (by rw [partitionColumnShift_length])
      simpa only [Module.Basis.repr_self, Finsupp.single_apply, ite_true, mul_one] using hh
    · rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right hνμ, mul_zero]
      by_cases hν : partitionLength ν ≤ N
      · obtain ⟨d, _, hd⟩ := finite_orientedParameterDualMacdonald_fullColumn i N n ν hν
        have hh := orientedParameterDualMacdonald_repr_of_polynomial_smul i N (n + N)
          (homogeneousColumnMultiply N n (orientedParameterDualMacdonaldBasis i n ν))
          (orientedParameterDualMacdonaldBasis i (n + N) (partitionColumnShift N ν hν)) d
          (by rw [homogeneousColumnMultiply_polynomial]; exact hd)
          (partitionColumnShift N μ hμ) (by rw [partitionColumnShift_length])
        have hne : partitionColumnShift N ν hν ≠ partitionColumnShift N μ hμ :=
          fun h => hνμ (partitionColumnShift_injective N ν μ hν hμ h)
        simpa only [Module.Basis.repr_self, Finsupp.single_apply, hne, ite_false, mul_zero] using hh
      · exact orientedParameterDualMacdonald_repr_eq_zero_of_specialize i N (n + N)
          _ (by rw [homogeneousColumnMultiply_polynomial,
            finite_orientedParameterDualMacdonald_eq_zero_of_length i N n ν (lt_of_not_ge hν), mul_zero])
          (partitionColumnShift N μ hμ) (by rw [partitionColumnShift_length])
  exact ⟨c, hc, fun f => DFunLike.congr_fun hlin f⟩

theorem orientedParameterDualMacdonald_elementary_one_column_descent (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition n) (hμ : partitionLength μ ≤ N)
    (ν : Nat.Partition (n + 1)) (hν : partitionLength ν ≤ N)
    (hdegree : (n + N) + 1 = (n + 1) + N)
    (hcoef : (orientedParameterDualMacdonaldBasis i ((n + 1) + N)).repr
      (homogeneousElementaryOneMultiplyAt (n + N) ((n + 1) + N) hdegree
        (orientedParameterDualMacdonaldBasis i (n + N) (partitionColumnShift N μ hμ)))
      (partitionColumnShift N ν hν) ≠ 0) :
    (orientedParameterDualMacdonaldBasis i (n + 1)).repr
      (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis i n μ)) ν ≠ 0 := by
  classical
  obtain ⟨a, ha, he⟩ := finite_orientedParameterDualMacdonald_fullColumn i N n μ hμ
  let F := homogeneousElementaryOneMultiplyAt (n + N) ((n + 1) + N) hdegree
    (orientedParameterDualMacdonaldBasis i (n + N) (partitionColumnShift N μ hμ))
  let G := homogeneousColumnMultiply N (n + 1)
    (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis i n μ))
  have hpoly : homogeneousPolynomialSpecialize RationalFunction N ((n + 1) + N) G =
      a • homogeneousPolynomialSpecialize RationalFunction N ((n + 1) + N) F := by
    change homogeneousPolynomialSpecialize RationalFunction N ((n + 1) + N)
        (homogeneousColumnMultiply N (n + 1)
          (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis i n μ))) =
      a • homogeneousPolynomialSpecialize RationalFunction N ((n + 1) + N)
        (homogeneousElementaryOneMultiplyAt (n + N) ((n + 1) + N) hdegree
          (orientedParameterDualMacdonaldBasis i (n + N) (partitionColumnShift N μ hμ)))
    rw [homogeneousColumnMultiply_polynomial, homogeneousPolynomialSpecialize_elementary_one,
      homogeneousPolynomialSpecialize_elementary_oneAt]
    have hh := congrArg (fun P : MvPolynomial (Fin N) RationalFunction =>
      (specialize RationalFunction N (elementary RationalFunction 1)).val * P) he
    simpa only [mul_left_comm, mul_smul_comm] using hh
  have hcoord := orientedParameterDualMacdonald_repr_of_polynomial_smul i N ((n + 1) + N)
    G F a hpoly (partitionColumnShift N ν hν) (by rw [partitionColumnShift_length])
  obtain ⟨b, _, hb⟩ := orientedParameterDualMacdonald_column_coordinate i N (n + 1) ν hν
  have hG := hb (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis i n μ))
  intro hz
  rw [hz, mul_zero] at hG
  have hprod : a * (orientedParameterDualMacdonaldBasis i ((n + 1) + N)).repr F
      (partitionColumnShift N ν hν) = 0 := hcoord.symm.trans hG
  exact hcoef ((mul_eq_zero.mp hprod).resolve_left ha)


@[expose] noncomputable def homogeneousCompletePerp (N n : ℕ) :
    homogeneousSubmodule RationalFunction (n + N) →ₗ[RationalFunction] homogeneousSubmodule RationalFunction n where
  toFun f := ⟨perp RationalFunction (complete RationalFunction N) f.val,
    by
      change SymmetricFunction.IsHomogeneous (perp RationalFunction (complete RationalFunction N) f.val) n
      simpa only [Nat.add_sub_cancel] using perp_isHomogeneous RationalFunction
        (complete_isHomogeneous RationalFunction N) f.property⟩
  map_add' f g := Subtype.ext (map_add (perp RationalFunction (complete RationalFunction N)) f.val g.val)
  map_smul' c f := Subtype.ext (map_smul (perp RationalFunction (complete RationalFunction N)) c f.val)

theorem homogeneousCompletePerp_coe (N n : ℕ) (f : homogeneousSubmodule RationalFunction (n + N)) :
    (homogeneousCompletePerp N n f).val = perp RationalFunction (complete RationalFunction N) f.val := rfl

theorem homogeneousCompletePerp_firstRow (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition n) (hμ : partitionLength μ.conjugate ≤ N) :
    ∃ c : RationalFunction, c ≠ 0 ∧ homogeneousCompletePerp N n
        (orientedParameterDualMacdonaldBasis i (n + N) (partitionFirstRowInsert N μ hμ)) =
      c • orientedParameterDualMacdonaldBasis i n μ := by
  obtain ⟨c, hc, he⟩ := orientedParameterDualMacdonald_firstRow i N n μ hμ
  refine ⟨c, hc, Subtype.ext ?_⟩
  change perp RationalFunction (complete RationalFunction N)
      (orientedParameterDualMacdonaldBasis i (n + N) (partitionFirstRowInsert N μ hμ)).val = _
  rw [perp_complete_eq_addOneCoefficient]
  exact he

theorem homogeneousCompletePerp_oriented_above (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition (n + N)) (hμ : partitionLength μ.conjugate < N) :
    homogeneousCompletePerp N n (orientedParameterDualMacdonaldBasis i (n + N) μ) = 0 := by
  apply Subtype.ext
  exact orientedParameterDualMacdonald_perp_complete_above i N n μ hμ

theorem orientedParameterDualMacdonald_firstRow_coordinate (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition n) (hμ : partitionLength μ.conjugate ≤ N) :
    ∃ c : RationalFunction, c ≠ 0 ∧ ∀ f : homogeneousSubmodule RationalFunction (n + N),
      (∀ ν, (orientedParameterDualMacdonaldBasis i (n + N)).repr f ν ≠ 0 →
        partitionLength ν.conjugate ≤ N) →
      (orientedParameterDualMacdonaldBasis i n).repr (homogeneousCompletePerp N n f) μ =
        c * (orientedParameterDualMacdonaldBasis i (n + N)).repr f (partitionFirstRowInsert N μ hμ) := by
  classical
  obtain ⟨c, hc, hlead⟩ := homogeneousCompletePerp_firstRow i N n μ hμ
  let inserted := partitionFirstRowInsert N μ hμ
  let F := ((orientedParameterDualMacdonaldBasis i n).coord μ).comp (homogeneousCompletePerp N n)
  have hFlead : F (orientedParameterDualMacdonaldBasis i (n + N) inserted) = c := by
    change (orientedParameterDualMacdonaldBasis i n).repr
      (homogeneousCompletePerp N n (orientedParameterDualMacdonaldBasis i (n + N) inserted)) μ = c
    rw [hlead, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [ite_true, smul_eq_mul, mul_one]
  refine ⟨c, hc, ?_⟩
  intro f hflag
  have hexp := congrArg (fun g : homogeneousSubmodule RationalFunction (n + N) => F g)
    ((orientedParameterDualMacdonaldBasis i (n + N)).sum_repr f)
  simp only [map_sum, map_smul, smul_eq_mul] at hexp
  change F f = c * (orientedParameterDualMacdonaldBasis i (n + N)).repr f inserted
  rw [← hexp, Finset.sum_eq_single inserted]
  · rw [hFlead, mul_comm]
  · intro ν _ hν
    by_cases hcν : (orientedParameterDualMacdonaldBasis i (n + N)).repr f ν = 0
    · rw [hcν, zero_mul]
    · have hνN := hflag ν hcν
      have hFν : F (orientedParameterDualMacdonaldBasis i (n + N) ν) = 0 := by
        change (orientedParameterDualMacdonaldBasis i n).repr
          (homogeneousCompletePerp N n (orientedParameterDualMacdonaldBasis i (n + N) ν)) μ = 0
        obtain hlt | heq := lt_or_eq_of_le hνN
        · rw [homogeneousCompletePerp_oriented_above i N n ν hlt, map_zero, Finsupp.zero_apply]
        · let tail := (partitionColumnRemove N n ν.conjugate heq).conjugate
          have htail : partitionLength tail.conjugate ≤ N := by
            simpa only [tail, Nat.Partition.conjugate_conjugate] using partitionColumnRemove_length N n ν.conjugate heq
          have hrestore : partitionFirstRowInsert N tail htail = ν :=
            partitionFirstRowInsert_remove N n ν heq
          obtain ⟨d, _, hd⟩ := homogeneousCompletePerp_firstRow i N n tail htail
          rw [hrestore] at hd
          rw [hd, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
          have htailμ : tail ≠ μ := by
            intro he
            apply hν
            calc
              ν = partitionFirstRowInsert N tail htail := hrestore.symm
              _ = inserted := by simp only [he, inserted]
          rw [ite_eq_right htailμ, smul_zero]
      rw [hFν, mul_zero]
  · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]


theorem addOneAlphabet_elementary_one :
    addOneAlphabet RationalFunction (elementary RationalFunction 1) =
      Polynomial.C (elementary RationalFunction 1) + Polynomial.X := by
  rw [← powerSum_one, addOneAlphabet_powerSum, show ((1 : ℕ+) : ℕ) = 1 from rfl, pow_one]

theorem homogeneousCompletePerp_elementary_one_top (N n : ℕ)
    (hdegree : (n + N) + 1 = n + (N + 1)) (f : homogeneousSubmodule RationalFunction (n + N))
    (hf : (addOneAlphabet RationalFunction f.val).coeff (N + 1) = 0) :
    homogeneousCompletePerp (N + 1) n
        (homogeneousElementaryOneMultiplyAt (n + N) (n + (N + 1)) hdegree f) =
      homogeneousCompletePerp N n f := by
  apply Subtype.ext
  rw [homogeneousCompletePerp_coe, homogeneousCompletePerp_coe, homogeneousElementaryOneMultiplyAt_coe]
  simp only [perp_complete_eq_addOneCoefficient, map_mul, addOneAlphabet_elementary_one,
    add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
    hf, mul_zero, zero_add]

theorem orientedParameterDualMacdonald_elementary_one_firstRow_boundAt (i : Fin 2)
    (n m : ℕ) (h : n + 1 = m) (μ : Nat.Partition n) (ν : Nat.Partition m)
    (hν : (orientedParameterDualMacdonaldBasis i m).repr
      (homogeneousElementaryOneMultiplyAt n m h (orientedParameterDualMacdonaldBasis i n μ)) ν ≠ 0) :
    partitionLength ν.conjugate ≤ partitionLength μ.conjugate + 1 := by
  subst m
  rw [homogeneousElementaryOneMultiplyAt_self] at hν
  exact orientedParameterDualMacdonald_elementary_one_firstRow_bound i n μ ν hν

theorem partitionColumnShift_height_mono (N M : ℕ) {n : ℕ} (μ : Nat.Partition n)
    (hμ : partitionLength μ ≤ N) (hNM : N ≤ M) :
    YoungDiagram.ofPartition (partitionColumnShift N μ hμ) ≤
      YoungDiagram.ofPartition (partitionColumnShift M μ (hμ.trans hNM)) := by
  apply (diagram_le_iff_rowLen _ _).mpr
  intro i
  change partitionPaddedRow (partitionColumnShift N μ hμ) i ≤
    partitionPaddedRow (partitionColumnShift M μ (hμ.trans hNM)) i
  by_cases hi : i < N
  · rw [partitionColumnShift_row N μ hμ ⟨i, hi⟩,
      partitionColumnShift_row M μ (hμ.trans hNM) ⟨i, hi.trans_le hNM⟩]
  · rw [partitionPaddedRow_eq_zero _ (by rw [partitionColumnShift_length]; omega)]
    exact Nat.zero_le _

theorem orientedParameterDualMacdonald_elementary_one_new_length_remove (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition (n + N)) (hμ : partitionLength μ = N)
    (ν : Nat.Partition (n + (N + 1))) (hν : partitionLength ν = N + 1)
    (hdegree : (n + N) + 1 = n + (N + 1))
    (hcoef : (orientedParameterDualMacdonaldBasis i (n + (N + 1))).repr
      (homogeneousElementaryOneMultiplyAt (n + N) (n + (N + 1)) hdegree
        (orientedParameterDualMacdonaldBasis i (n + N) μ)) ν ≠ 0) :
    partitionColumnRemove N n μ hμ = partitionColumnRemove (N + 1) n ν hν := by
  classical
  let tailμ := partitionColumnRemove N n μ hμ
  let tailν := partitionColumnRemove (N + 1) n ν hν
  have htμ : partitionLength tailμ.conjugate.conjugate ≤ N := by
    simpa only [tailμ, Nat.Partition.conjugate_conjugate] using partitionColumnRemove_length N n μ hμ
  have htν : partitionLength tailν.conjugate.conjugate ≤ N + 1 := by
    simpa only [tailν, Nat.Partition.conjugate_conjugate] using partitionColumnRemove_length (N + 1) n ν hν
  have hrμ : partitionFirstRowInsert N tailμ.conjugate htμ = μ.conjugate := by
    simpa only [tailμ, Nat.Partition.conjugate_conjugate] using
      partitionFirstRowInsert_remove N n μ.conjugate (by simpa only [Nat.Partition.conjugate_conjugate] using hμ)
  have hrν : partitionFirstRowInsert (N + 1) tailν.conjugate htν = ν.conjugate := by
    simpa only [tailν, Nat.Partition.conjugate_conjugate] using
      partitionFirstRowInsert_remove (N + 1) n ν.conjugate (by simpa only [Nat.Partition.conjugate_conjugate] using hν)
  let f := homogeneousElementaryOneMultiplyAt (n + N) (n + (N + 1)) hdegree
    (orientedParameterDualMacdonaldBasis i.rev (n + N) μ.conjugate)
  have hflag : ∀ ξ, (orientedParameterDualMacdonaldBasis i.rev (n + (N + 1))).repr f ξ ≠ 0 →
      partitionLength ξ.conjugate ≤ N + 1 := by
    intro ξ hξ
    have hh := orientedParameterDualMacdonald_elementary_one_firstRow_boundAt i.rev
      (n + N) (n + (N + 1)) hdegree μ.conjugate ξ hξ
    simpa only [Nat.Partition.conjugate_conjugate, hμ] using hh
  obtain ⟨c, hc, hread⟩ := orientedParameterDualMacdonald_firstRow_coordinate i.rev (N + 1) n tailν.conjugate htν
  have hreadf := hread f hflag
  rw [hrν] at hreadf
  have hnonzero : (orientedParameterDualMacdonaldBasis i.rev n).repr
      (homogeneousCompletePerp (N + 1) n f) tailν.conjugate ≠ 0 := by
    rw [hreadf]
    exact mul_ne_zero hc
      ((orientedParameterDualMacdonald_elementary_one_conjugateAt_ne_zero_iff i
        (n + N) (n + (N + 1)) hdegree μ ν).mp hcoef)
  have habove : (addOneAlphabet RationalFunction
      (orientedParameterDualMacdonaldBasis i.rev (n + N) μ.conjugate).val).coeff (N + 1) = 0 :=
    orientedParameterDualMacdonald_addOne_coeff_above i.rev (n + N) μ.conjugate (N + 1)
      (by simpa only [Nat.Partition.conjugate_conjugate, hμ] using Nat.lt_succ_self N)
  have htop := homogeneousCompletePerp_elementary_one_top N n hdegree
    (orientedParameterDualMacdonaldBasis i.rev (n + N) μ.conjugate) habove
  obtain ⟨a, _, hlead⟩ := homogeneousCompletePerp_firstRow i.rev N n tailμ.conjugate htμ
  rw [hrμ] at hlead
  change (orientedParameterDualMacdonaldBasis i.rev n).repr
      (homogeneousCompletePerp (N + 1) n
        (homogeneousElementaryOneMultiplyAt (n + N) (n + (N + 1)) hdegree
          (orientedParameterDualMacdonaldBasis i.rev (n + N) μ.conjugate))) tailν.conjugate ≠ 0 at hnonzero
  rw [htop, hlead, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply] at hnonzero
  have ht : tailμ.conjugate = tailν.conjugate := by
    by_contra hn
    rw [ite_eq_right hn, smul_zero] at hnonzero
    exact hnonzero rfl
  have hh := congrArg Nat.Partition.conjugate ht
  simpa only [Nat.Partition.conjugate_conjugate] using hh

theorem orientedParameterDualMacdonald_elementary_one_new_length_contains (i : Fin 2) (N n : ℕ)
    (μ : Nat.Partition (n + N)) (hμ : partitionLength μ = N)
    (ν : Nat.Partition (n + (N + 1))) (hν : partitionLength ν = N + 1)
    (hdegree : (n + N) + 1 = n + (N + 1))
    (hcoef : (orientedParameterDualMacdonaldBasis i (n + (N + 1))).repr
      (homogeneousElementaryOneMultiplyAt (n + N) (n + (N + 1)) hdegree
        (orientedParameterDualMacdonaldBasis i (n + N) μ)) ν ≠ 0) :
    YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν := by
  have ht := orientedParameterDualMacdonald_elementary_one_new_length_remove i N n μ hμ ν hν hdegree hcoef
  have hsource := partitionColumnShift_remove N n μ hμ
  have htarget := partitionColumnShift_remove (N + 1) n ν hν
  have hh := partitionColumnShift_height_mono N (N + 1)
    (partitionColumnRemove N n μ hμ) (partitionColumnRemove_length N n μ hμ) (Nat.le_succ N)
  have htarget' : partitionColumnShift (N + 1) (partitionColumnRemove N n μ hμ)
      ((partitionColumnRemove_length N n μ hμ).trans (Nat.le_succ N)) = ν := by
    simpa only [ht] using htarget
  simpa only [hsource, htarget'] using hh


theorem partitionLength_le_degree {n : ℕ} (μ : Nat.Partition n) : partitionLength μ ≤ n := by
  have h := diagramRemoveColumn_card (YoungDiagram.ofPartition μ)
  rw [YoungDiagram.card_ofPartition] at h
  change _ + partitionLength μ = n at h
  omega

theorem partitionLength_pos_of_degree_pos {n : ℕ} (μ : Nat.Partition n) (hn : 0 < n) :
    0 < partitionLength μ := by
  by_contra hnot
  have hl : partitionLength μ = 0 := by omega
  have hs := partitionRowPrefix_at_length μ
  rw [hl, partitionRowPrefix_zero] at hs
  omega

theorem orientedParameterDualMacdonald_elementary_one_supportAt (n : ℕ) :
    ∀ (i : Fin 2) (m : ℕ) (h : n + 1 = m) (μ : Nat.Partition n) (ν : Nat.Partition m),
      (orientedParameterDualMacdonaldBasis i m).repr
          (homogeneousElementaryOneMultiplyAt n m h (orientedParameterDualMacdonaldBasis i n μ)) ν ≠ 0 →
        YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i m h μ ν hcoef
    classical
    by_cases hn : n = 0
    · subst n
      intro c hc
      have hp := Finset.card_pos.mpr (show (YoungDiagram.ofPartition μ).cells.Nonempty from ⟨c, hc⟩)
      change 0 < (YoungDiagram.ofPartition μ).card at hp
      rw [YoungDiagram.card_ofPartition] at hp
      omega
    · generalize hμ : partitionLength μ = N
      have hN : N ≤ n := by simpa only [hμ] using partitionLength_le_degree μ
      have hNpos : 0 < N := by
        simpa only [hμ] using partitionLength_pos_of_degree_pos μ (Nat.pos_of_ne_zero hn)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hN
      have hn : n = k + N := by omega
      clear hk
      rcases hn with rfl
      obtain hsame | hnew := orientedParameterDualMacdonald_elementary_one_length_casesAt i (k + N) m h μ ν hcoef
      · have hν : partitionLength ν = N := hsame.trans hμ
        have hm : m = (k + 1) + N := by omega
        rcases hm with rfl
        let tailμ := partitionColumnRemove N k μ hμ
        let tailν := partitionColumnRemove N (k + 1) ν hν
        have htμ : partitionLength tailμ ≤ N := partitionColumnRemove_length N k μ hμ
        have htν : partitionLength tailν ≤ N := partitionColumnRemove_length N (k + 1) ν hν
        have hshift : (orientedParameterDualMacdonaldBasis i ((k + 1) + N)).repr
            (homogeneousElementaryOneMultiplyAt (k + N) ((k + 1) + N) h
              (orientedParameterDualMacdonaldBasis i (k + N) (partitionColumnShift N tailμ htμ)))
            (partitionColumnShift N tailν htν) ≠ 0 := by
          simpa only [tailμ, tailν, partitionColumnShift_remove] using hcoef
        have hdesc := orientedParameterDualMacdonald_elementary_one_column_descent i N k
          tailμ htμ tailν htν h hshift
        have hsmall := ih k (by omega) i (k + 1) rfl tailμ tailν
          (by rw [homogeneousElementaryOneMultiplyAt_self]; exact hdesc)
        have hcol := partitionColumnShift_mono N tailμ tailν htμ htν hsmall
        simpa only [tailμ, tailν, partitionColumnShift_remove] using hcol
      · have hν : partitionLength ν = N + 1 := by simpa only [hμ] using hnew
        have hm : m = k + (N + 1) := by omega
        rcases hm with rfl
        exact orientedParameterDualMacdonald_elementary_one_new_length_contains i N k μ hμ ν hν h hcoef

theorem orientedParameterDualMacdonald_elementary_one_support (i : Fin 2) (n : ℕ)
    (μ : Nat.Partition n) (ν : Nat.Partition (n + 1))
    (hcoef : (orientedParameterDualMacdonaldBasis i (n + 1)).repr
      (homogeneousElementaryOneMultiply n (orientedParameterDualMacdonaldBasis i n μ)) ν ≠ 0) :
    YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν := by
  apply orientedParameterDualMacdonald_elementary_one_supportAt n i (n + 1) rfl μ ν
  rw [homogeneousElementaryOneMultiplyAt_self]
  exact hcoef

theorem modifiedMacdonald_elementary_one_homogeneous_support (n : ℕ)
    (μ : Nat.Partition n) (ν : Nat.Partition (n + 1))
    (hcoef : (modifiedMacdonaldBasis (n + 1)).repr
      (homogeneousElementaryOneMultiply n (modifiedMacdonaldBasis n μ)) ν ≠ 0) :
    YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν := by
  apply orientedParameterDualMacdonald_elementary_one_support 0 n μ ν
  rw [orientedParameterDualMacdonaldBasis_zero, orientedParameterDualMacdonaldBasis_zero]
  exact (parameterDualMacdonald_elementary_one_repr_ne_zero_iff 0 n μ ν).mpr hcoef


end LeanSF.CoefficientField
