module

public import Papers.QtKostka.WordAlgebra
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The polynomial of possible next values

Appending a letter replaces exactly one linear factor. Division by the old
monic linear factor works before specializing the prefix. This allows the
coefficients to be constructed inside the word algebra, without inverting
any of the differences between values.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Polynomial

variable {n b : ℕ} {K : Type*} [Field K]

/-- The polynomial with the n possible next values as roots. -/
noncomputable def letterPolynomial (t : K) (γ : Fin n → ℕ) :
    Polynomial (MvPolynomial (Fin n) K) :=
  ∏ i, (X - C (nextValue t γ i))

/-- All roots have been included with monic linear factors. -/
theorem letterPolynomial_monic (t : K) (γ : Fin n → ℕ) : (letterPolynomial t γ).Monic :=
  monic_prod_X_sub_C _ _

/-- Its degree equals the size of the whole alphabet. -/
theorem letterPolynomial_degree (t : K) (γ : Fin n → ℕ) : (letterPolynomial t γ).natDegree = n := by
  rw [letterPolynomial, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]

/-- Each possible last letter indeed gives a root of the polynomial. -/
theorem letterPolynomial_eval (t : K) (γ : Fin n → ℕ) (i : Fin n) :
    (letterPolynomial t γ).eval (nextValue t γ i) = 0 := by
  rw [letterPolynomial, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- At the newly read letter the next value is multiplied by the parameter. -/
theorem nextValue_append_self (t : K) (γ : Fin n → ℕ) (i : Fin n) :
    nextValue t (appendContent γ i) i = MvPolynomial.C t * nextValue t γ i := by
  simp only [nextValue, appendContent, ite_true, pow_succ, map_mul]
  rw [mul_comm (MvPolynomial.C (t ^ γ i)), mul_assoc]

/-- Replacing the old root by its multiple gives the polynomial for the extended word. -/
theorem letterPolynomial_append (t : K) (γ : Fin n → ℕ) (i : Fin n) :
    letterPolynomial t (appendContent γ i) =
      (X - C (MvPolynomial.C t * nextValue t γ i)) *
        (letterPolynomial t γ /ₘ (X - C (nextValue t γ i))) := by
  unfold letterPolynomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), nextValue_append_self]
  conv_rhs =>
    arg 2
    arg 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by
    simp only [nextValue, appendContent, ite_eq_right (Finset.mem_erase.mp hk).1]

/-- Evaluation as a ring homomorphism on the word algebra. -/
noncomputable def atWord (t : K) (v : Fin b → Fin n) :
    wordAlgebra n b t →+* MvPolynomial (Fin n) K :=
  (Pi.evalRingHom (fun _ => MvPolynomial (Fin n) K) v).comp
    (wordAlgebra n b t).val.toRingHom

/-- Prefix functions included in the next word algebra. -/
noncomputable def prefixInclusion (n b : ℕ) (t : K) :
    wordAlgebra n b t →+* wordAlgebra n (b+1) t :=
  ((prefixPull n b K).comp (wordAlgebra n b t).val).codRestrict (wordAlgebra n (b+1) t)
    (fun f => prefixPull_mem f.property) |>.toRingHom

/-- Specializing an included coefficient recovers specialization at the prefix. -/
theorem atWord_prefixInclusion (t : K) (v : Fin b → Fin n) (i : Fin n) :
    (atWord t (snocWord v i)).comp (prefixInclusion n b t) = atWord t v := by
  apply RingHom.ext
  intro f
  exact prefixPull_snoc f.val v i

/-- Last coordinate as an element of the extended algebra. -/
noncomputable def lastLetterValue (n b : ℕ) (t : K) : wordAlgebra n (b+1) t :=
  ⟨wordCoord n t (Fin.last b), wordCoord_mem n t _⟩

/-- Specialization of the last coordinate. -/
theorem atWord_lastLetterValue (t : K) (v : Fin b → Fin n) (i : Fin n) :
    atWord t (snocWord v i) (lastLetterValue n b t) = nextValue t (wordContent v) i :=
  wordValue_last t v i

/-- Specializing a coefficient from the ground ring simply returns that coefficient. -/
theorem atWord_constant (t : K) (v : Fin b → Fin n) :
    (atWord t v).comp (algebraMap (MvPolynomial (Fin n) K) (wordAlgebra n b t)) =
      RingHom.id _ := by
  apply RingHom.ext
  intro p
  rfl

/-- A simultaneous polynomial lift of all the root polynomials. In particular every
coefficient is a function of the prefix values with coefficients in the original ring. -/
theorem exists_letterPolynomial_lift (n b : ℕ) (t : K) :
    ∃ P : Polynomial (wordAlgebra n b t),
      ∀ v, P.map (atWord t v) = letterPolynomial t (wordContent v) := by
  induction b with
  | zero =>
    refine ⟨(letterPolynomial t (0 : Fin n → ℕ)).map (algebraMap _ _), fun v => ?_⟩
    rw [map_map, atWord_constant, Polynomial.map_id, wordContent, prefixContent_zero]
  | succ b ih =>
    obtain ⟨P, hp⟩ := ih
    let x := lastLetterValue n b t
    let c := algebraMap (MvPolynomial (Fin n) K) (wordAlgebra n (b+1) t) (MvPolynomial.C t)
    refine ⟨(X - C (c * x)) * (P.map (prefixInclusion n b t) /ₘ (X - C x)), fun w => ?_⟩
    induction w using snocWord_cases with
    | h v i =>
      have hc : atWord t (snocWord v i) c = MvPolynomial.C t := rfl
      have hx : atWord t (snocWord v i) x = nextValue t (wordContent v) i :=
        atWord_lastLetterValue t v i
      rw [Polynomial.map_mul, map_divByMonic _ (monic_X_sub_C _), map_map,
        atWord_prefixInclusion, hp, Polynomial.map_sub, Polynomial.map_sub, map_X, map_C, map_C,
        _root_.map_mul, hc, hx, wordContent_snoc, letterPolynomial_append]

/-- The coefficient claim in the proof of Lemma A.4, for every exponent. -/
theorem letterPolynomial_coeff_mem (n b : ℕ) (t : K) (e : ℕ) :
    (fun v => (letterPolynomial t (wordContent v)).coeff e) ∈ wordAlgebra n b t := by
  obtain ⟨P, hp⟩ := exists_letterPolynomial_lift n b t
  have h : (fun v => (letterPolynomial t (wordContent v)).coeff e) = (P.coeff e).val := by
    funext v
    rw [← hp, coeff_map]
    rfl
  rw [h]
  exact (P.coeff e).property

/-- The lift is monic of the same degree for a nonempty alphabet. This is checked
at all words, since evaluating at a single word need not be injective. -/
theorem exists_monic_letterPolynomial (hn : 0 < n) (b : ℕ) (t : K) :
    ∃ P : Polynomial (wordAlgebra n b t), P.Monic ∧ P.natDegree = n ∧
      ∀ v, P.map (atWord t v) = letterPolynomial t (wordContent v) := by
  obtain ⟨P, hp⟩ := exists_letterPolynomial_lift n b t
  have hcf (v : Fin b → Fin n) (e : ℕ) :
      (P.coeff e).val v = (letterPolynomial t (wordContent v)).coeff e := by
    rw [← hp, coeff_map]
    rfl
  have hdeg : P.natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro e he
    apply Subtype.ext
    funext v
    rw [hcf]
    exact coeff_eq_zero_of_natDegree_lt (by rw [letterPolynomial_degree]; exact he)
  have h1 : P.coeff n = 1 := by
    apply Subtype.ext
    funext v
    rw [hcf]
    change _ = 1
    simpa only [letterPolynomial_degree] using (letterPolynomial_monic t (wordContent v)).coeff_natDegree
  have hm := monic_of_natDegree_le_of_coeff_eq_one n hdeg h1
  let v : Fin b → Fin n := fun _ => ⟨0, hn⟩
  refine ⟨P, hm, ?_, hp⟩
  rw [← hm.natDegree_map (atWord t v), hp, letterPolynomial_degree]

end LeanSF.QtKostka
