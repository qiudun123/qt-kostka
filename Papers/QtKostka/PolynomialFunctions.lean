module

public import Papers.QtKostka.PermutationSum

/-!
# Polynomial functions and global orthogonality

The integer cutoff has a separate negative branch. For nonnegative degrees
the space is the image of mathlib's total degree submodule under evaluation
on the orbit of the position values.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial FunctionSpace

variable {K : Type*} [Field K] {n : ℕ}

/-- Evaluation at every word, linear over the field of coefficients. -/
noncomputable def evaluateWords (x : Fin n → K) :
    MvPolynomial (Fin n) K →ₗ[K] (StandardWord n → K) :=
  LinearMap.pi fun T => (aeval (wordCoordinates x T)).toLinearMap

/-- The value at a word is the ordinary evaluation at its coordinates. -/
theorem evaluateWords_apply (x : Fin n → K) (p : MvPolynomial (Fin n) K) (T : StandardWord n) :
    evaluateWords x p T = eval (wordCoordinates x T) p := by
  change aeval (wordCoordinates x T) p = _
  rw [aeval_eq_eval]

/-- The filtration of polynomial functions in Definition 3.4. -/
noncomputable def polynomialFunctions (x : Fin n → K) (d : ℤ) :
    Submodule K (StandardWord n → K) :=
  if 0 ≤ d then (restrictTotalDegree (Fin n) K d.toNat).map (evaluateWords x) else ⊥

/-- Negative degrees give only the zero function. -/
theorem polynomialFunctions_neg (x : Fin n → K) {d : ℤ} (hd : d < 0) :
    polynomialFunctions x d = ⊥ := ite_eq_right (not_le.mpr hd)

/-- At a nonnegative cutoff the subspace consists of evaluations of polynomials
whose total degree is at most that cutoff. -/
theorem mem_polynomialFunctions {x : Fin n → K} {d : ℤ} (hd : 0 ≤ d)
    {f : StandardWord n → K} : f ∈ polynomialFunctions x d ↔
      ∃ p : MvPolynomial (Fin n) K, (p.totalDegree : ℤ) ≤ d ∧ evaluateWords x p = f := by
  rw [polynomialFunctions, ite_eq_left hd, Submodule.mem_map]
  refine exists_congr fun p => and_congr ?_ Iff.rfl
  rw [mem_restrictTotalDegree]
  omega

/-- Increasing the cutoff preserves membership. -/
theorem polynomialFunctions_mono (x : Fin n → K) : Monotone (polynomialFunctions x) := by
  intro d d' h
  by_cases hd : 0 ≤ d
  · intro f hf
    obtain ⟨p, hp, rfl⟩ := (mem_polynomialFunctions hd).mp hf
    exact (mem_polynomialFunctions (hd.trans h)).mpr ⟨p, hp.trans h, rfl⟩
  · rw [polynomialFunctions_neg x (lt_of_not_ge hd)]
    exact bot_le

/-- Pointwise products respect the integer filtration, including the negative part. -/
theorem mul_mem_polynomialFunctions {x : Fin n → K} {d e : ℤ} {f g : StandardWord n → K}
    (hf : f ∈ polynomialFunctions x d) (hg : g ∈ polynomialFunctions x e) :
    f * g ∈ polynomialFunctions x (d + e) := by
  by_cases hd : 0 ≤ d
  · by_cases he : 0 ≤ e
    · obtain ⟨p, hp, rfl⟩ := (mem_polynomialFunctions hd).mp hf
      obtain ⟨q, hq, rfl⟩ := (mem_polynomialFunctions he).mp hg
      refine (mem_polynomialFunctions (add_nonneg hd he)).mpr ⟨p * q, ?_, ?_⟩
      · have := totalDegree_mul p q
        omega
      · ext T
        simp only [evaluateWords_apply, map_mul, Pi.mul_apply]
    · rw [polynomialFunctions_neg x (lt_of_not_ge he), Submodule.mem_bot] at hg
      rw [hg, mul_zero]
      exact Submodule.zero_mem _
  · rw [polynomialFunctions_neg x (lt_of_not_ge hd), Submodule.mem_bot] at hf
    rw [hf, zero_mul]
    exact Submodule.zero_mem _

/-- Summing a function below the staircase cutoff gives zero in characteristic two. -/
theorem sum_polynomialFunctions [CharP K 2] {x : Fin n → K} {d : ℤ}
    (hd : d < (n.choose 2 : ℤ)) {f : StandardWord n → K} (hf : f ∈ polynomialFunctions x d) :
    ∑ T, f T = 0 := by
  by_cases h : 0 ≤ d
  · obtain ⟨p, hp, rfl⟩ := (mem_polynomialFunctions h).mp hf
    simp only [evaluateWords_apply]
    exact sum_polynomial_words x p (by omega)
  · rw [polynomialFunctions_neg x (lt_of_not_ge h), Submodule.mem_bot] at hf
    simp [hf]

/-- Global orthogonality for every integer and every labeling of positions. -/
theorem polynomialFunctions_orthogonal [CharP K 2] (x : Fin n → K) (d : ℤ) :
    polynomialFunctions x ((n.choose 2 : ℤ) - d - 1) ≤
      orthogonal (polynomialFunctions x d) := by
  intro g hg
  rw [mem_orthogonal]
  intro f hf
  exact sum_polynomialFunctions (by omega) (mul_mem_polynomialFunctions hf hg)

end LeanSF.QtKostka
