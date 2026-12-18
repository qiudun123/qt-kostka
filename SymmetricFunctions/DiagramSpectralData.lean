module

public import SymmetricFunctions.CoefficientField
public import SymmetricFunctions.YoungDiagramCoordinates

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## DiagramParameterPolynomial -/

section

/-! Young-diagram B polynomials in actual independent q,t coordinates, with exact cell coefficients. -/

@[expose] public section

namespace LeanSF.CoefficientField

noncomputable def cellParameterExponent (c : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 c.2 + Finsupp.single 1 c.1

@[simp] theorem cellParameterExponent_zero (c : ℕ × ℕ) : cellParameterExponent c 0 = c.2 := by
  simp [cellParameterExponent]

@[simp] theorem cellParameterExponent_one (c : ℕ × ℕ) : cellParameterExponent c 1 = c.1 := by
  simp [cellParameterExponent]

theorem cellParameterExponent_injective : Function.Injective cellParameterExponent := by
  intro c d h
  have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) h
  have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) h
  simp only [cellParameterExponent_zero] at h0
  simp only [cellParameterExponent_one] at h1
  exact Prod.ext h1 h0

@[simp] theorem cellParameterExponent_origin : cellParameterExponent (0, 0) = 0 := by
  simp [cellParameterExponent]

theorem cellParameterExponent_ne_zero {c : ℕ × ℕ} (hc : c ≠ (0, 0)) :
    cellParameterExponent c ≠ 0 := by
  intro h
  apply hc
  apply cellParameterExponent_injective
  rw [h, cellParameterExponent_origin]

noncomputable def cellParameterMonomial (c : ℕ × ℕ) : ParameterPolynomial :=
  MvPolynomial.monomial (cellParameterExponent c) 1

theorem cellParameterMonomial_eq_powers (c : ℕ × ℕ) :
    cellParameterMonomial c = (MvPolynomial.X 0 : ParameterPolynomial) ^ c.2 * MvPolynomial.X 1 ^ c.1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]
  rfl

theorem cellParameterMonomial_ne_one {c : ℕ × ℕ} (hc : c ≠ (0, 0)) :
    cellParameterMonomial c ≠ 1 := by
  intro h
  have hh := congrArg (fun f : ParameterPolynomial => f.coeff (cellParameterExponent c)) h
  simp only [cellParameterMonomial, MvPolynomial.coeff_monomial, ite_true,
    MvPolynomial.coeff_one, ite_eq_right (Ne.symm (cellParameterExponent_ne_zero hc))] at hh
  exact one_ne_zero hh

noncomputable def diagramBPolynomial (D : YoungDiagram) : ParameterPolynomial :=
  ∑ c ∈ D.cells, cellParameterMonomial c

theorem coeff_diagramBPolynomial (D : YoungDiagram) (c : ℕ × ℕ) :
    (diagramBPolynomial D).coeff (cellParameterExponent c) = if c ∈ D then 1 else 0 := by
  classical
  simp only [diagramBPolynomial, MvPolynomial.coeff_sum, cellParameterMonomial,
    MvPolynomial.coeff_monomial, cellParameterExponent_injective.eq_iff]
  simp

theorem diagramBPolynomial_injective : Function.Injective diagramBPolynomial := by
  intro D E h
  apply SetLike.ext
  intro c
  have hc := congrArg (fun f : ParameterPolynomial => f.coeff (cellParameterExponent c)) h
  rw [coeff_diagramBPolynomial, coeff_diagramBPolynomial] at hc
  by_cases hD : c ∈ D <;> by_cases hE : c ∈ E <;> simp_all

end LeanSF.CoefficientField

end

/-! ## DiagramSpectralData -/

section

/-! Concrete diagram B,T,Pi scalars and separated candidate D0 values over the actual field Q(q,t). -/

@[expose] public section

namespace LeanSF.CoefficientField

noncomputable def cellParameterWeight (c : ℕ × ℕ) : RationalFunction := q ^ c.2 * t ^ c.1

theorem polynomialEmbedding_cellParameterMonomial (c : ℕ × ℕ) :
    algebraMap ParameterPolynomial RationalFunction (cellParameterMonomial c) = cellParameterWeight c := by
  simp only [cellParameterMonomial_eq_powers, map_mul, map_pow, cellParameterWeight, q, t, parameter]

theorem cellParameterWeight_eq_coarm_coleg (D : YoungDiagram) {c : ℕ × ℕ} (hc : c ∈ D) :
    cellParameterWeight c = q ^ diagramCoarm D c * t ^ diagramColeg D c := by
  rw [diagramCoarm_eq_column D hc, diagramColeg_eq_row D hc]
  rfl

theorem cellParameterWeight_ne_zero (c : ℕ × ℕ) : cellParameterWeight c ≠ 0 := by
  unfold cellParameterWeight q t
  exact mul_ne_zero (pow_ne_zero _ (parameter_ne_zero 0)) (pow_ne_zero _ (parameter_ne_zero 1))

@[simp] theorem cellParameterWeight_origin : cellParameterWeight (0, 0) = 1 := by
  simp [cellParameterWeight]

theorem cellParameterWeight_ne_one {c : ℕ × ℕ} (hc : c ≠ (0, 0)) : cellParameterWeight c ≠ 1 := by
  intro h
  apply cellParameterMonomial_ne_one hc
  apply polynomialEmbedding_injective
  rw [polynomialEmbedding_cellParameterMonomial, map_one]
  exact h

theorem one_sub_cellParameterWeight_ne_zero {c : ℕ × ℕ} (hc : c ≠ (0, 0)) :
    1 - cellParameterWeight c ≠ 0 := sub_ne_zero.mpr (Ne.symm (cellParameterWeight_ne_one hc))

noncomputable def diagramB (D : YoungDiagram) : RationalFunction :=
  algebraMap ParameterPolynomial RationalFunction (diagramBPolynomial D)

theorem diagramB_eq_sum (D : YoungDiagram) : diagramB D = ∑ c ∈ D.cells, cellParameterWeight c := by
  simp only [diagramB, diagramBPolynomial, map_sum, polynomialEmbedding_cellParameterMonomial]

theorem diagramB_eq_coarm_coleg (D : YoungDiagram) :
    diagramB D = ∑ c ∈ D.cells, q ^ diagramCoarm D c * t ^ diagramColeg D c := by
  rw [diagramB_eq_sum]
  apply Finset.sum_congr rfl
  intro c hc
  exact cellParameterWeight_eq_coarm_coleg D hc

theorem diagramB_injective : Function.Injective diagramB := by
  intro D E h
  apply diagramBPolynomial_injective
  exact polynomialEmbedding_injective h

noncomputable def diagramBWithoutOrigin (D : YoungDiagram) : RationalFunction :=
  ∑ c ∈ D.cells.erase (0, 0), cellParameterWeight c

theorem diagramBWithoutOrigin_eq_sub_one (D : YoungDiagram) (hD : 0 < D.card) :
    diagramBWithoutOrigin D = diagramB D - 1 := by
  have hs := Finset.sum_erase_add D.cells cellParameterWeight ((diagramOrigin_mem_iff D).mpr hD)
  rw [cellParameterWeight_origin, ← diagramB_eq_sum D] at hs
  exact eq_sub_iff_add_eq.mpr hs

noncomputable def diagramT (D : YoungDiagram) : RationalFunction :=
  ∏ c ∈ D.cells, cellParameterWeight c

noncomputable def diagramPi (D : YoungDiagram) : RationalFunction :=
  ∏ c ∈ D.cells.erase (0, 0), (1 - cellParameterWeight c)

theorem diagramT_eq_coarm_coleg (D : YoungDiagram) :
    diagramT D = ∏ c ∈ D.cells, q ^ diagramCoarm D c * t ^ diagramColeg D c := by
  apply Finset.prod_congr rfl
  intro c hc
  exact cellParameterWeight_eq_coarm_coleg D hc

theorem diagramPi_eq_coarm_coleg (D : YoungDiagram) :
    diagramPi D = ∏ c ∈ D.cells.erase (0, 0), (1 - q ^ diagramCoarm D c * t ^ diagramColeg D c) := by
  apply Finset.prod_congr rfl
  intro c hc
  rw [cellParameterWeight_eq_coarm_coleg D (Finset.mem_erase.mp hc).2]

theorem diagramT_ne_zero (D : YoungDiagram) : diagramT D ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro c _
  exact cellParameterWeight_ne_zero c

theorem diagramPi_ne_zero (D : YoungDiagram) : diagramPi D ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro c hc
  exact one_sub_cellParameterWeight_ne_zero (Finset.mem_erase.mp hc).1

noncomputable def diagramTUnit (D : YoungDiagram) : RationalFunctionˣ := Units.mk0 (diagramT D) (diagramT_ne_zero D)

noncomputable def diagramPiUnit (D : YoungDiagram) : RationalFunctionˣ := Units.mk0 (diagramPi D) (diagramPi_ne_zero D)

@[simp] theorem diagramB_bot : diagramB ⊥ = 0 := by simp [diagramB_eq_sum]

@[simp] theorem diagramT_bot : diagramT ⊥ = 1 := by simp [diagramT]

@[simp] theorem diagramPi_bot : diagramPi ⊥ = 1 := by simp [diagramPi]

noncomputable def diagramCandidateEigenvalue (D : YoungDiagram) : RationalFunction := 1 - M * diagramB D

theorem diagramCandidateEigenvalue_injective : Function.Injective diagramCandidateEigenvalue := by
  intro D E h
  apply diagramB_injective
  apply mul_left_cancel₀ M_ne_zero
  exact sub_right_inj.mp h

noncomputable def partitionB {n : ℕ} (μ : Nat.Partition n) : RationalFunction := diagramB (YoungDiagram.ofPartition μ)

noncomputable def partitionT {n : ℕ} (μ : Nat.Partition n) : RationalFunction := diagramT (YoungDiagram.ofPartition μ)

noncomputable def partitionPi {n : ℕ} (μ : Nat.Partition n) : RationalFunction := diagramPi (YoungDiagram.ofPartition μ)

noncomputable def partitionCandidateEigenvalue {n : ℕ} (μ : Nat.Partition n) : RationalFunction :=
  diagramCandidateEigenvalue (YoungDiagram.ofPartition μ)

theorem partitionB_injective (n : ℕ) : Function.Injective (partitionB (n := n)) :=
  (diagramB_injective).comp (partitionDiagram_injective n)

theorem partitionCandidateEigenvalue_injective (n : ℕ) : Function.Injective (partitionCandidateEigenvalue (n := n)) :=
  (diagramCandidateEigenvalue_injective).comp (partitionDiagram_injective n)

theorem partitionT_ne_zero {n : ℕ} (μ : Nat.Partition n) : partitionT μ ≠ 0 := diagramT_ne_zero _

theorem partitionPi_ne_zero {n : ℕ} (μ : Nat.Partition n) : partitionPi μ ≠ 0 := diagramPi_ne_zero _

end LeanSF.CoefficientField

end

