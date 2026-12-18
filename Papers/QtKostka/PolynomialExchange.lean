module

public import Papers.QtKostka.ExchangeFamily
public import SymmetricFunctions.Models.MarkedPolynomials
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial representatives for the two actions

The marked-polynomial operator in the library has eigenvalues 1 and -t.
Adding (t-1) times the identity gives the normalization of the paper.
The existing divided difference takes place inside the polynomial ring.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial MarkedPolynomial

variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} {i j : Fin n}

/-- The renormalized operator on the original coefficient ring. -/
noncomputable def polynomialExchange (t : R) (hij : i ≠ j) :
    Module.End R (MvPolynomial (Fin n) R) :=
  hecke hij t + (t - 1) • LinearMap.id

/-- The divided-difference formula with the second variable in the numerator. -/
theorem polynomialExchange_apply (t : R) (hij : i ≠ j) (p : MvPolynomial (Fin n) R) :
    polynomialExchange t hij p =
      t • rename (Equiv.swap i j) p + (t - 1) • (X j * dividedDifference hij p) := by
  change hecke hij t p + (t - 1) • p = _
  rw [hecke_apply]
  have h := dividedDifference_spec hij p
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_one]
  linear_combination (C t - 1) * h

/-- The polynomial identity after multiplication by the difference of the variables. -/
theorem polynomialExchange_numerator (t : R) (hij : i ≠ j) (p : MvPolynomial (Fin n) R) :
    (X j - X i) * polynomialExchange t hij p =
      C (t - 1) * X j * p + (X j - C t * X i) * rename (Equiv.swap i j) p := by
  change (X j - X i) * (hecke hij t p + (t - 1) • p) = _
  rw [mul_add, hecke_numerator]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  ring

/-- Multiplication of the divided difference by a single variable
does not raise the original degree. -/
theorem dividedDifference_degree (hij : i ≠ j) (p : MvPolynomial (Fin n) R) :
    (X j * dividedDifference hij p).totalDegree ≤ p.totalDegree := by
  have hn : (X j - X i : MvPolynomial (Fin n) R) ≠ 0 := markDifference_ne_zero hij
  have hpos : 1 ≤ (X j - X i : MvPolynomial (Fin n) R).totalDegree := by
    by_contra! h
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp h)
    exact hn (by simpa only [coeff_sub, coeff_zero_X, sub_self, map_zero] using he)
  by_cases hz : dividedDifference hij p = 0
  · simp [hz]
  have hd := (totalDegree_sub p (rename (Equiv.swap i j) p)).trans
    (max_le le_rfl (totalDegree_rename_le _ p))
  rw [dividedDifference_spec hij, totalDegree_mul_of_isDomain hn hz] at hd
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X]
  exact (Nat.add_le_add_right hpos _).trans hd

/-- The renormalized polynomial action is filtered in both orientations. -/
theorem polynomialExchange_degree (t : R) (hij : i ≠ j) (p : MvPolynomial (Fin n) R) :
    (polynomialExchange t hij p).totalDegree ≤ p.totalDegree := by
  rw [polynomialExchange_apply]
  apply (totalDegree_add _ _).trans
  exact max_le ((totalDegree_smul_le _ _).trans (totalDegree_rename_le _ _))
    ((totalDegree_smul_le _ _).trans (dividedDifference_degree hij p))

/-- Intertwining with evaluation on the orbit after any scalar specialization
for which the position values are distinct. -/
theorem polynomialExchange_eval {K : Type*} [Field K] (φ : R →+* K)
    (t : R) (hij : i ≠ j) {x : Fin n → K} (hx : Function.Injective x)
    (p : MvPolynomial (Fin n) R) (T : StandardWord n) :
    eval₂Hom φ (wordCoordinates x T) (polynomialExchange t hij p) =
      orbitExchange (φ t) x i j (fun U => eval₂Hom φ (wordCoordinates x U) p) T := by
  have hn := (wordCoordinates_injective hx T).ne hij
  rw [orbitExchange_apply, exchange_eq _ hn, eq_div_iff (sub_ne_zero.mpr hn.symm), mul_comm]
  have h := congrArg (eval₂Hom φ (wordCoordinates x T)) (polynomialExchange_numerator t hij p)
  simp only [map_mul, map_sub, map_one, map_add, eval₂Hom_C, eval₂Hom_X', eval₂Hom_rename] at h
  exact h

end LeanSF.QtKostka
