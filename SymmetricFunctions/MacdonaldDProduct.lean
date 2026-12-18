module

public import SymmetricFunctions.VertexProduct
public import SymmetricFunctions.D0Operator
public import SymmetricFunctions.ParameterComplete

/-! Concrete D-mode product recurrences on all divided-complete factors, for arbitrary integers. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

theorem macdonaldD_mul (k : ℤ) (f g : Symmetric) :
    macdonaldD k (f * g) = polynomialCoefficientContract RationalFunction Symmetric
      (fun r => macdonaldD (k + r) g) (addMAlphabet f) :=
  vertexOperator_mul RationalFunction denominatorUnit k f g

theorem macdonaldD_mul_eq_sum_range (k : ℤ) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) (g : Symmetric) :
    macdonaldD k (f * g) = ∑ r ∈ Finset.range (n + 1),
      (addMAlphabet f).coeff r * macdonaldD (k + r) g :=
  vertexOperator_mul_eq_sum_range RationalFunction denominatorUnit k hf g

theorem macdonaldD_mul_parameterComplete (i : Fin 2) (n : ℕ) (k : ℤ) (g : Symmetric) :
    macdonaldD k (parameterComplete i n * g) = ∑ r ∈ Finset.range (n + 1),
      (if r = 0 then 1 else 1 - parameter i.rev) •
        (parameterComplete i (n - r) * macdonaldD (k + r) g) := by
  rw [macdonaldD_mul_eq_sum_range k (parameterComplete_isHomogeneous i n)]
  apply Finset.sum_congr rfl
  intro r hr
  have hrn : r ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  rw [coeff_addMAlphabet, starPerp_elementary_parameterComplete, ite_eq_left hrn, smul_mul_assoc]

theorem macdonaldD_mul_parameterComplete_recurrence (i : Fin 2) (n : ℕ) (k : ℤ) (g : Symmetric) :
    macdonaldD k (parameterComplete i n * g) = parameterComplete i n * macdonaldD k g +
      (1 - parameter i.rev) • (∑ r ∈ Finset.range n,
        parameterComplete i (n - (r + 1)) * macdonaldD (k + (r + 1 : ℕ)) g) := by
  rw [macdonaldD_mul_parameterComplete, Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, ite_false, ite_true, one_smul, Nat.sub_zero, Nat.cast_zero, add_zero]
  rw [← Finset.smul_sum, add_comm]

end LeanSF.CoefficientField
