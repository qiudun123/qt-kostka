module

public import SymmetricFunctions.ParameterCompleteCoordinates
public import SymmetricFunctions.MacdonaldDProduct

/-! A finite recursive polynomial computation of every integer D mode on every divided-complete product. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def parameterProductMode (i : Fin 2) : List ℕ → ℤ → Symmetric
  | [], k => parameterCompleteCoordinates i (signedElementaryInt RationalFunction k)
  | n :: parts, k => elementary RationalFunction n * parameterProductMode i parts k +
      (1 - parameter i.rev) • (∑ r ∈ Finset.range n, elementary RationalFunction (n - (r + 1)) *
        parameterProductMode i parts (k + (r + 1 : ℕ)))

theorem parameterProductMode_nil (i : Fin 2) (k : ℤ) :
    parameterProductMode i [] k =
      if 0 ≤ k then (-1 : RationalFunction) ^ k.toNat • oneMinusParameter i (complete RationalFunction k.toNat) else 0 := by
  rw [parameterProductMode]
  by_cases hk : 0 ≤ k
  · rw [signedElementaryInt, ite_eq_left hk, map_smul, parameterCompleteCoordinates_elementary,
      ite_eq_left hk]
  · rw [signedElementaryInt_of_neg RationalFunction (not_le.mp hk), map_zero, ite_eq_right hk]

theorem parameterProductMode_eq_coordinateD (i : Fin 2) (parts : List ℕ) (k : ℤ) :
    parameterProductMode i parts k = parameterCompleteCoordinates i
      (macdonaldD k (parts.map (parameterComplete i)).prod) := by
  induction parts generalizing k with
  | nil =>
    rw [List.map_nil, List.prod_nil, macdonaldD_one]
    rfl
  | cons n parts ih =>
    rw [parameterProductMode]
    simp only [List.map_cons, List.prod_cons]
    rw [macdonaldD_mul_parameterComplete_recurrence]
    simp only [map_add, map_mul, map_smul, map_sum,
      parameterCompleteCoordinates_parameterComplete, ← ih]

theorem parameterCompleteProduct_eq_list_rows (i : Fin 2) {n : ℕ} (μ : Nat.Partition n) :
    parameterCompleteProduct i μ = ((List.ofFn (partitionRow μ)).map (parameterComplete i)).prod := by
  rw [← List.ofFn_comp', List.prod_ofFn, parameterCompleteProduct_eq_prod_rows]

theorem parameterProductMode_partition (i : Fin 2) {n : ℕ} (μ : Nat.Partition n) (k : ℤ) :
    parameterProductMode i (List.ofFn (partitionRow μ)) k =
      parameterCompleteCoordinates i (macdonaldD k (parameterCompleteProduct i μ)) := by
  rw [parameterProductMode_eq_coordinateD, parameterCompleteProduct_eq_list_rows]

end LeanSF.CoefficientField
