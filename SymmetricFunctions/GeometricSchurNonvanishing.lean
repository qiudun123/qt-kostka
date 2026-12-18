module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import SymmetricFunctions.GeometricCompleteClearing
public import SymmetricFunctions.SchurAlternant

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## GeometricFallingPolynomial -/

section

/-! Monic geometric falling products give a genuine Vandermonde evaluation matrix after nonzero column scaling. -/

@[expose] public section

namespace LeanSF.GeometricPolynomial

noncomputable def fallingProduct (R : Type*) [CommRing R] (q : R) (d : ℕ) : Polynomial R :=
  ∏ s ∈ Finset.range d, (Polynomial.X - Polynomial.C (q ^ s))

theorem fallingProduct_monic (R : Type*) [CommRing R] (q : R) (d : ℕ) :
    (fallingProduct R q d).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C (q ^ s))

theorem fallingProduct_natDegree (R : Type*) [CommRing R] [Nontrivial R] (q : R) (d : ℕ) :
    (fallingProduct R q d).natDegree = d := by
  rw [fallingProduct, Polynomial.natDegree_prod_of_monic (Finset.range d)
    (fun s => Polynomial.X - Polynomial.C (q ^ s)) (fun s _ => Polynomial.monic_X_sub_C (q ^ s))]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

theorem fallingProduct_eval (R : Type*) [CommRing R] (q x : R) (d : ℕ) :
    (fallingProduct R q d).eval x = ∏ s ∈ Finset.range d, (x - q ^ s) := by
  simp only [fallingProduct, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]

noncomputable def fallingScale (R : Type*) [Field R] (q : R) (d : ℕ) : R :=
  ∏ s ∈ Finset.range d, (-(q ^ s)⁻¹)

theorem fallingScale_ne_zero (R : Type*) [Field R] (q : R) (hq : q ≠ 0) (d : ℕ) :
    fallingScale R q d ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun s _ => neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero s hq)))

theorem normalized_fallingProduct_eval (R : Type*) [Field R] (q : R) (hq : q ≠ 0) (x : R) (d : ℕ) :
    (∏ s ∈ Finset.range d, (1 - x * (q ^ s)⁻¹)) =
      fallingScale R q d * (fallingProduct R q d).eval x := by
  rw [fallingScale, fallingProduct_eval, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  field_simp [pow_ne_zero s hq]; ring

theorem geometricFallingMatrix_det_ne_zero (R : Type*) [Field R] (q : R) (hq : q ≠ 0)
    {N : ℕ} (v : Fin N → R) (hv : Function.Injective v) :
    (Matrix.of (fun i j : Fin N => ∏ s ∈ Finset.range (j : ℕ), (1 - v i * (q ^ s)⁻¹))).det ≠ 0 := by
  have hV := Matrix.det_vandermonde_ne_zero_iff.mpr hv
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
    (fun j => fallingProduct R q (j : ℕ)) (fun j => fallingProduct_natDegree R q j)
    (fun j => fallingProduct_monic R q j)] at hV
  have hM : (Matrix.of (fun i j : Fin N =>
      ∏ s ∈ Finset.range (j : ℕ), (1 - v i * (q ^ s)⁻¹))) =
      Matrix.of (fun i j : Fin N => fallingScale R q (j : ℕ) * (fallingProduct R q (j : ℕ)).eval (v i)) := by
    apply Matrix.ext
    intro i j
    exact normalized_fallingProduct_eval R q hq (v i) j
  rw [hM, Matrix.det_mul_row (fun j : Fin N => fallingScale R q (j : ℕ))
    (fun i j : Fin N => (fallingProduct R q (j : ℕ)).eval (v i))]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => fallingScale_ne_zero R q hq j)) hV

end LeanSF.GeometricPolynomial

end

/-! ## GeometricSchurNonvanishing -/

section

/-! Actual geometric Jacobi-Trudi Schur evaluations never vanish when q is nonzero and has no positive power equal to one. -/

@[expose] public section

namespace LeanSF

theorem powers_injective_of_one_sub_pow_ne_zero (R : Type*) [Field R] (q : R)
    (hq0 : q ≠ 0) (hq : ∀ j : ℕ+, 1 - q ^ (j : ℕ) ≠ 0) :
    Function.Injective (fun r : ℕ => q ^ r) := by
  have hn {a b : ℕ} (hab : a < b) : q ^ a ≠ q ^ b := by
    intro h
    apply hq ⟨b - a, Nat.sub_pos_of_lt hab⟩
    change 1 - q ^ (b - a) = 0
    rw [pow_sub₀ q hq0 hab.le, ← h, mul_inv_cancel₀ (pow_ne_zero a hq0), sub_self]
  intro a b h
  rcases lt_trichotomy a b with hab | hab | hab
  · exact False.elim (hn hab h)
  · exact hab
  · exact False.elim (hn hab h.symm)

namespace SymmetricFunction

theorem geometricAlphabet_schur_ne_zero (R : Type*) [Field R] [Algebra ℚ R]
    (q : R) (hq0 : q ≠ 0) (hq : ∀ j : ℕ+, 1 - q ^ (j : ℕ) ≠ 0)
    {n : ℕ} (μ : Nat.Partition n) : geometricAlphabet R q (schur R μ) ≠ 0 := by
  let N := partitionLength μ
  let r : Fin N → ℕ := partitionAlternantExponent μ N
  let M : Matrix (Fin N) (Fin N) R := fun i j =>
    geometricAlphabet R q (completeInt R ((partitionRow μ i : ℤ) - (i : ℕ) + (j : ℕ)))
  have hv : Function.Injective (fun i : Fin N => q ^ r i) :=
    (powers_injective_of_one_sub_pow_ne_zero R q hq0 hq).comp
      (partitionAlternantExponent_strictAnti μ N).injective
  have hF := GeometricPolynomial.geometricFallingMatrix_det_ne_zero R q hq0
    (fun i : Fin N => q ^ r i) hv
  have hM : (Matrix.of (fun i j : Fin N => geometricCompleteDenominator R q (r i) * M i j.rev)) =
      Matrix.of (fun i j : Fin N => ∏ s ∈ Finset.range (j : ℕ), (1 - q ^ r i * (q ^ s)⁻¹)) := by
    apply Matrix.ext
    intro i j
    have hindex : (partitionRow μ i : ℤ) - (i : ℕ) + (j.rev : ℕ) = (r i : ℤ) - (j : ℕ) := by
      simpa only [Fin.rev_rev, partitionPaddedRow_fin] using
        (partitionAlternantExponent_sub_rev μ N i j.rev).symm
    change geometricCompleteDenominator R q (r i) *
      geometricAlphabet R q (completeInt R ((partitionRow μ i : ℤ) - (i : ℕ) + (j.rev : ℕ))) =
      ∏ s ∈ Finset.range (j : ℕ), (1 - q ^ r i * (q ^ s)⁻¹)
    rw [hindex, geometricAlphabet_completeInt_cleared R q hq0 hq]
  intro h
  have hmap : (geometricAlphabet R q).mapMatrix (jacobiTrudiMatrix R μ) = M := by
    apply Matrix.ext
    intro i j
    rfl
  have hz : M.det = 0 := by
    simpa only [schur, AlgHom.map_det, hmap] using h
  have hzero : (Matrix.of (fun i j : Fin N => geometricCompleteDenominator R q (r i) * M i j.rev)).det = 0 := by
    change (Matrix.of (fun i j : Fin N => geometricCompleteDenominator R q (r i) *
      (M.submatrix id (Fin.revPerm : Equiv.Perm (Fin N))) i j)).det = 0
    rw [Matrix.det_mul_column (fun i : Fin N => geometricCompleteDenominator R q (r i))
      (M.submatrix id (Fin.revPerm : Equiv.Perm (Fin N))), Matrix.det_permute', hz, mul_zero, mul_zero]
  rw [hM] at hzero
  exact hF hzero

end SymmetricFunction
end LeanSF

end

