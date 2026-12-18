module

public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Basis.Basic
public import SymmetricFunctions.PolynomialLinearMap

/-! # Collected definitions and supporting lemmas

The following sections retain the original namespaces, local assumptions,
visibility defaults, attributes and proof text. Former import paths are kept
as compatibility modules. See Verification/Consolidation.json for the map.
-/

public section

/-! ## QPochhammerBasis -/

section

/-! The genuine finite q-Pochhammer polynomials form a basis after any integral-domain coefficient extension. -/

@[expose] public section

namespace LeanSF.QPochhammer

variable (R : Type*) [Field R]

noncomputable def numerator (q : R) (j : ℕ) : Polynomial R :=
  ∏ s ∈ Finset.range j, (1 - Polynomial.C (q ^ s) * Polynomial.X)

noncomputable def denominator (q : R) (j : ℕ) : R :=
  ∏ s ∈ Finset.range j, (1 - q ^ (s + 1))

noncomputable def polynomial (q : R) (j : ℕ) : Polynomial R :=
  Polynomial.C (denominator R q j)⁻¹ * numerator R q j

theorem denominator_ne_zero (q : R) (hq : ∀ n : ℕ+, 1 - q ^ (n : ℕ) ≠ 0) (j : ℕ) :
    denominator R q j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun s _ => hq ⟨s + 1, Nat.succ_pos s⟩)

theorem numerator_degree (q : R) (hq : q ≠ 0) (j : ℕ) :
    (numerator R q j).degree = j := by
  induction j with
  | zero => simp [numerator]
  | succ j ih =>
    have hqj := pow_ne_zero j hq
    have hl : (1 - Polynomial.C (q ^ j) * Polynomial.X : Polynomial R).degree = 1 := by
      rw [Polynomial.degree_sub_eq_right_of_degree_lt, Polynomial.degree_C_mul_X hqj]
      rw [Polynomial.degree_one, Polynomial.degree_C_mul_X hqj]
      exact_mod_cast Nat.zero_lt_one
    rw [numerator, Finset.prod_range_succ, ← numerator, Polynomial.degree_mul, ih, hl]
    exact_mod_cast rfl

theorem polynomial_degree (q : R) (hq : q ≠ 0)
    (hp : ∀ n : ℕ+, 1 - q ^ (n : ℕ) ≠ 0) (j : ℕ) :
    (polynomial R q j).degree = j := by
  rw [polynomial, Polynomial.degree_mul, Polynomial.degree_C
    (inv_ne_zero (denominator_ne_zero R q hp j)), numerator_degree R q hq, zero_add]

@[simp] theorem polynomial_zero (q : R) : polynomial R q 0 = 1 := by
  simp [polynomial, denominator, numerator]

theorem polynomial_eval (q z : R) (j : ℕ) :
    (polynomial R q j).eval z = (denominator R q j)⁻¹ *
      ∏ s ∈ Finset.range j, (1 - q ^ s * z) := by
  simp only [polynomial, numerator, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]

theorem polynomial_eval_one (q : R) {j : ℕ} (hj : 0 < j) :
    (polynomial R q j).eval 1 = 0 := by
  rw [polynomial_eval]
  have hz : (∏ s ∈ Finset.range j, (1 - q ^ s * 1)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
    simp
  rw [hz, mul_zero]

theorem polynomial_eval_q (q : R) (hp : ∀ n : ℕ+, 1 - q ^ (n : ℕ) ≠ 0) (j : ℕ) :
    (polynomial R q j).eval q = 1 := by
  rw [polynomial_eval]
  have h : (∏ s ∈ Finset.range j, (1 - q ^ s * q)) = denominator R q j := by
    simp only [denominator, pow_succ]
  rw [h, inv_mul_cancel₀ (denominator_ne_zero R q hp j)]

variable (A : Type*) [CommRing A] [IsDomain A] [Algebra R A]

noncomputable def sequence (q : R) (hq : q ≠ 0)
    (hp : ∀ n : ℕ+, 1 - q ^ (n : ℕ) ≠ 0) : Polynomial.Sequence A where
  elems' j := Polynomial.map (algebraMap R A) (polynomial R q j)
  degree_eq' j := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap R A).injective,
      polynomial_degree R q hq hp j]

theorem sequence_leadingCoeff_isUnit (q : R) (hq : q ≠ 0)
    (hp : ∀ n : ℕ+, 1 - q ^ (n : ℕ) ≠ 0) (j : ℕ) :
    IsUnit ((sequence R A q hq hp) j).leadingCoeff := by
  change IsUnit (Polynomial.map (algebraMap R A) (polynomial R q j)).leadingCoeff
  rw [Polynomial.leadingCoeff_map_of_injective (algebraMap R A).injective]
  apply IsUnit.map (algebraMap R A)
  apply isUnit_iff_ne_zero.mpr
  apply Polynomial.leadingCoeff_ne_zero.mpr
  apply Polynomial.degree_ne_bot.mp
  rw [polynomial_degree R q hq hp j]
  exact WithBot.coe_ne_bot

noncomputable def basis (q : R) (hq : q ≠ 0)
    (hp : ∀ n : ℕ+, 1 - q ^ (n : ℕ) ≠ 0) : Module.Basis ℕ A (Polynomial A) :=
  (sequence R A q hq hp).basis (sequence_leadingCoeff_isUnit R A q hq hp)

@[simp] theorem basis_apply (q : R) (hq : q ≠ 0)
    (hp : ∀ n : ℕ+, 1 - q ^ (n : ℕ) ≠ 0) (j : ℕ) :
    basis R A q hq hp j = Polynomial.map (algebraMap R A) (polynomial R q j) :=
  Polynomial.Sequence.basis_eq_self _ _ j

end LeanSF.QPochhammer

namespace LeanSF.PolynomialSequence

variable {A : Type*} [CommRing A] [IsDomain A]

theorem repr_eq_zero_of_degree_lt (S : Polynomial.Sequence A)
    (h : ∀ j, IsUnit (S j).leadingCoeff) (P : Polynomial A) {j : ℕ}
    (hP : P.degree < j) : (S.basis h).repr P j = 0 := by
  have hm : P ∈ Submodule.span A ((S.basis h) '' Set.Iio j) := by
    have hfun : (S.basis h : ℕ → Polynomial A) = S := by
      funext i
      exact Polynomial.Sequence.basis_eq_self _ _ i
    rw [hfun, S.span_degreeLT (fun i _ => h i), Polynomial.mem_degreeLT]
    exact hP
  have hs := (S.basis h).repr_support_subset_of_mem_span (Set.Iio j) hm
  apply Finsupp.notMem_support_iff.mp
  intro hj
  exact (lt_irrefl j) (hs hj)

theorem sum_repr_range (S : Polynomial.Sequence A) (h : ∀ j, IsUnit (S j).leadingCoeff)
    (P : Polynomial A) (d : ℕ) (hP : P.natDegree ≤ d) :
    (∑ j ∈ Finset.range (d + 1), (S.basis h).repr P j • S j) = P := by
  classical
  have hs : ((S.basis h).repr P).support ⊆ Finset.range (d + 1) := by
    intro j hj
    by_contra hnot
    have hdeg : P.degree < j := by
      apply lt_of_le_of_lt Polynomial.degree_le_natDegree
      exact_mod_cast lt_of_le_of_lt hP (by simpa only [Finset.mem_range, Nat.lt_succ_iff,
        not_le] using hnot)
    exact (Finsupp.mem_support_iff.mp hj) (repr_eq_zero_of_degree_lt S h P hdeg)
  calc
    _ = ∑ j ∈ Finset.range (d + 1), (S.basis h).repr P j • S.basis h j := by
      simp only [Polynomial.Sequence.basis_eq_self]
    _ = ((S.basis h).repr P).sum (fun j a => a • S.basis h j) := by
      symm
      exact Finsupp.sum_of_support_subset _ hs _ (fun j _ => zero_smul A (S.basis h j))
    _ = P := (S.basis h).linearCombination_repr P

end LeanSF.PolynomialSequence

end

/-! ## QPochhammerCoordinates -/

section

/-! Scalar q-Pochhammer coordinates commute with every coefficientwise linear map. -/

@[expose] public section

namespace LeanSF.QPochhammer

variable (R A : Type*) [Field R] [CommRing A] [IsDomain A] [Algebra R A]

theorem basis_repr_polynomialLinearMap (q : R) (hq : q ≠ 0)
    (hp : ∀ n : ℕ+, 1 - q ^ (n : ℕ) ≠ 0) (f : A →ₗ[R] A) (P : Polynomial A) (j : ℕ) :
    (basis R A q hq hp).repr (polynomialLinearMap f P) j =
      f ((basis R A q hq hp).repr P j) := by
  classical
  let b := basis R A q hq hp
  have hterm (i : ℕ) (a : A) : polynomialLinearMap f (a • b i) = f a • b i := by
    change polynomialLinearMap f (a • basis R A q hq hp i) = f a • basis R A q hq hp i
    rw [basis_apply]
    simp only [Algebra.smul_def, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [mul_comm (Polynomial.C a), mul_comm (Polynomial.C (f a))]
    exact polynomialLinearMap_map_mul_C f (polynomial R q i) a
  have heq : polynomialLinearMap f P =
      Finsupp.linearCombination A b ((b.repr P).mapRange f f.map_zero) := by
    calc
      polynomialLinearMap f P = polynomialLinearMap f (Finsupp.linearCombination A b (b.repr P)) :=
        congrArg (polynomialLinearMap f) (b.linearCombination_repr P).symm
      _ = (b.repr P).sum (fun i a => f a • b i) := by
        rw [Finsupp.linearCombination_apply, map_finsuppSum]
        exact Finsupp.sum_congr (fun i _ => hterm i _)
      _ = Finsupp.linearCombination A b ((b.repr P).mapRange f f.map_zero) := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index]
        intro i
        exact zero_smul A (b i)
  change b.repr (polynomialLinearMap f P) j = f (b.repr P j)
  rw [heq, b.repr_linearCombination, Finsupp.mapRange_apply]

end LeanSF.QPochhammer

end

