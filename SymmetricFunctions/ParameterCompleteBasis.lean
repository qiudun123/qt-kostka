module

public import SymmetricFunctions.ScaledCompleteBasis
public import SymmetricFunctions.ParameterComplete
public import SymmetricFunctions.PartitionRows

/-! The concrete q- and t-divided complete products form actual full partition bases. -/

@[expose] public section

open Module

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def parameterCompleteProduct (i : Fin 2) {n : ℕ} (μ : Nat.Partition n) : Symmetric :=
  inverseOneMinusParameter i (completeProduct RationalFunction μ)

noncomputable def parameterCompleteBasis (i : Fin 2) (n : ℕ) :
    Basis (Nat.Partition n) RationalFunction (homogeneousSubmodule RationalFunction n) :=
  inverseScaledCompleteBasis RationalFunction (oneMinusParameterUnit i) n

theorem parameterCompleteBasis_eq_product (i : Fin 2) (n : ℕ) (μ : Nat.Partition n) :
    (parameterCompleteBasis i n μ).val = parameterCompleteProduct i μ :=
  inverseScaledCompleteBasis_eq_product RationalFunction (oneMinusParameterUnit i) n μ

theorem parameterCompleteProduct_eq_multiset (i : Fin 2) {n : ℕ} (μ : Nat.Partition n) :
    parameterCompleteProduct i μ = (μ.parts.map (parameterComplete i)).prod :=
  inverseScaledCompleteProduct_eq_multiset RationalFunction (oneMinusParameterUnit i) μ

theorem parameterCompleteProduct_eq_prod_rows (i : Fin 2) {n : ℕ} (μ : Nat.Partition n) :
    parameterCompleteProduct i μ = ∏ j, parameterComplete i (partitionRow μ j) := by
  rw [parameterCompleteProduct, completeProduct_eq_prod_rows, map_prod]
  rfl

theorem parameterCompleteProduct_isHomogeneous (i : Fin 2) {n : ℕ} (μ : Nat.Partition n) :
    IsHomogeneous (parameterCompleteProduct i μ) n :=
  inverseOneMinusParameter_isHomogeneous i (completeProduct_isHomogeneous RationalFunction μ)

theorem parameterCompleteProduct_ne_zero (i : Fin 2) {n : ℕ} (μ : Nat.Partition n) :
    parameterCompleteProduct i μ ≠ 0 := by
  intro h
  apply (parameterCompleteBasis i n).ne_zero μ
  apply Subtype.ext
  rw [parameterCompleteBasis_eq_product]
  exact h

theorem parameterCompleteBasis_repr (i : Fin 2) (n : ℕ) (f : homogeneousSubmodule RationalFunction n) :
    (parameterCompleteBasis i n).repr f = (completeBasis RationalFunction n).repr
      (homogeneousPowerScaleEquiv RationalFunction (oneMinusParameterUnit i) n f) := rfl

theorem eq_sum_parameterCompleteProduct (i : Fin 2) (n : ℕ) (f : homogeneousSubmodule RationalFunction n) :
    f.val = ∑ μ : Nat.Partition n, (parameterCompleteBasis i n).repr f μ • parameterCompleteProduct i μ := by
  have h := congrArg Subtype.val ((parameterCompleteBasis i n).sum_repr f)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, parameterCompleteBasis_eq_product] using h.symm

end LeanSF.CoefficientField
