module

public import Papers.QtKostka.WordValues

/-!
# Diagonal products for interpolation

We separate the factors contributed by one occurrence so the same block
can be evaluated either at the diagonal word or at another last letter.
Homogeneity together with nonvanishing gives the exact total degree.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n b L : ℕ} {y : Fin n → ℤ} {K : Type*} [Field K] {t : K}

/-- One block in (A.4) as a function of a freely chosen last value. -/
noncomputable def wordBlock (L : ℕ) (y : Fin n → ℤ) (t : K)
    (γ : Fin n → ℕ) (i : Fin n) (x : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  ∏ k ∈ smallerKeys L y γ i, (x - nextValue t γ k)

/-- The diagonal in (A.4), with factors for all letters of smaller next key. -/
noncomputable def wordDelta (L : ℕ) (y : Fin n → ℤ) (t : K) (v : Fin b → Fin n) :
    MvPolynomial (Fin n) K :=
  ∏ a, wordBlock L y t (prefixContent v a.val) (v a) (wordValue t v a)

/-- Number of factors in the diagonal. -/
def wordDegree (L : ℕ) (y : Fin n → ℤ) (v : Fin b → Fin n) : ℕ :=
  ∑ a, (smallerKeys L y (prefixContent v a.val) (v a)).card

/-- Substitution of a letter with smaller next key annihilates the whole block. -/
theorem wordBlock_zero (t : K) {γ : Fin n → ℕ} {i j : Fin n}
    (h : nextKey L y γ j < nextKey L y γ i) :
    wordBlock L y t γ i (nextValue t γ j) = 0 := by
  exact Finset.prod_eq_zero (mem_smallerKeys.mpr h) (sub_self _)

/-- Every diagonal factor is a nonzero linear form. -/
theorem wordFactor_ne_zero (ht : t ≠ 0) {γ : Fin n → ℕ} {i k : Fin n}
    (h : k ∈ smallerKeys L y γ i) : nextValue t γ i - nextValue t γ k ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  exact (mem_smallerKeys.mp h).ne (congrArg _ (nextValue_injective ht γ e).symm)

/-- Every diagonal product is nonzero, including the empty product. -/
theorem wordDelta_ne_zero (ht : t ≠ 0) (L : ℕ) (y : Fin n → ℤ) (v : Fin b → Fin n) :
    wordDelta L y t v ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
  exact Finset.prod_ne_zero_iff.mpr fun _ hk => wordFactor_ne_zero ht hk

/-- A homogeneous linear input gives a block of the advertised degree. -/
theorem wordBlock_homogeneous (L : ℕ) (y : Fin n → ℤ) (t : K) (γ : Fin n → ℕ)
    (i : Fin n) {x : MvPolynomial (Fin n) K} (hx : x.IsHomogeneous 1) :
    (wordBlock L y t γ i x).IsHomogeneous (smallerKeys L y γ i).card := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, wordBlock] using
    IsHomogeneous.prod (smallerKeys L y γ i) (fun k => x - nextValue t γ k)
      (fun _ => 1) (fun k _ => hx.sub (nextValue_homogeneous t γ k))

/-- The whole product is homogeneous in the independent z variables. -/
theorem wordDelta_homogeneous (L : ℕ) (y : Fin n → ℤ) (t : K) (v : Fin b → Fin n) :
    (wordDelta L y t v).IsHomogeneous (wordDegree L y v) :=
  IsHomogeneous.prod _ _ _ fun a _ =>
    wordBlock_homogeneous L y t _ _ (wordValue_homogeneous t v a)

/-- The total degree in (A.4) equals the sum of the cardinalities. -/
theorem wordDelta_degree (ht : t ≠ 0) (L : ℕ) (y : Fin n → ℤ) (v : Fin b → Fin n) :
    (wordDelta L y t v).totalDegree = wordDegree L y v :=
  (wordDelta_homogeneous L y t v).totalDegree (wordDelta_ne_zero ht L y v)

/-- Appending one occurrence multiplies the diagonal by its final block. -/
theorem wordDelta_snoc (L : ℕ) (y : Fin n → ℤ) (t : K) (v : Fin b → Fin n) (i : Fin n) :
    wordDelta L y t (snocWord v i) = wordDelta L y t v *
      wordBlock L y t (wordContent v) i (nextValue t (wordContent v) i) := by
  unfold wordDelta
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc, prefixContent_snoc _ _ le_rfl,
    snocWord_castSucc, wordValue_castSucc, snocWord_last, wordValue_last, wordContent]
  congr 1
  exact Finset.prod_congr rfl fun a _ => by rw [prefixContent_snoc _ _ a.isLt.le]

/-- The number of new factors is the rank of the appended letter among next keys. -/
theorem wordDegree_snoc (L : ℕ) (y : Fin n → ℤ) (v : Fin b → Fin n) (i : Fin n) :
    wordDegree L y (snocWord v i) =
      wordDegree L y v + (smallerKeys L y (wordContent v) i).card := by
  unfold wordDegree
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc, prefixContent_snoc _ _ le_rfl,
    snocWord_castSucc, snocWord_last, wordContent]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [prefixContent_snoc _ _ a.isLt.le]

end LeanSF.QtKostka
