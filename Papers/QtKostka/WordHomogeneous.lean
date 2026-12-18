module

public import Papers.QtKostka.WordAlgebra

/-!
# Joint homogeneity in the coefficient and word variables

The homogeneous representative uses one grading for the disjoint union
of the z and x variables. Taking a homogeneous component commutes with
substitution at any word. This permits us to recover a representative of
a specified degree from pointwise homogeneity inside the word algebra.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial

variable {n b e : ℕ} {K : Type*} [Field K] {t : K} {f : WordFn n b K}

/-- Independent coefficient variables and the specialized word variables together. -/
noncomputable def wordPoint (t : K) (v : Fin b → Fin n) :
    Fin n ⊕ Fin b → MvPolynomial (Fin n) K :=
  Sum.elim X (wordValue t v)

/-- Evaluate a polynomial with the common grading of the two groups of variables. -/
noncomputable def jointWordEval (t : K) (p : MvPolynomial (Fin n ⊕ Fin b) K) : WordFn n b K :=
  fun v => aeval (wordPoint t v) p

/-- A single jointly homogeneous polynomial must represent the function at all words. -/
def WordHomogeneous (t : K) (e : ℕ) (f : WordFn n b K) : Prop :=
  ∃ p : MvPolynomial (Fin n ⊕ Fin b) K, p.IsHomogeneous e ∧ jointWordEval t p = f

/-- Joint substitution of a polynomial involving only z is the constant function. -/
theorem jointWordEval_inl (t : K) (p : MvPolynomial (Fin n) K) :
    jointWordEval (b := b) t (rename Sum.inl p) = fun _ => p := by
  funext v
  rw [jointWordEval, aeval_rename]
  change aeval X p = p
  rw [aeval_X_left]
  rfl

/-- Substitution of the variable in the second summand is the word coordinate. -/
theorem jointWordEval_inr (n : ℕ) (t : K) (a : Fin b) :
    jointWordEval t (X (Sum.inr a)) = wordCoord n t a := by
  funext v
  rw [jointWordEval, aeval_X]
  rfl

/-- Joint polynomials give functions in the original algebra. -/
theorem jointWordEval_mem (t : K) (p : MvPolynomial (Fin n ⊕ Fin b) K) :
    jointWordEval t p ∈ wordAlgebra n b t := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    have h : jointWordEval (n := n) (b := b) t (C r) = fun _ => C r :=
      funext fun _ => aeval_C _ _
    rw [h]
    exact wordConst_mem _ _ _
  | add p q hp hq =>
    have h : jointWordEval t (p + q) = jointWordEval t p + jointWordEval t q :=
      funext fun _ => map_add _ _ _
    rw [h]
    exact add_mem hp hq
  | mul_X p i hp =>
    have h : jointWordEval t (p * X i) = jointWordEval t p * jointWordEval t (X i) :=
      funext fun _ => map_mul _ _ _
    rw [h]
    apply mul_mem hp
    cases i with
    | inl k =>
      rw [← rename_X Sum.inl k, jointWordEval_inl]
      exact wordConst_mem _ _ _
    | inr a =>
      rw [jointWordEval_inr]
      exact wordCoord_mem _ _ _

/-- Every member of the word algebra also has a joint polynomial representative. -/
theorem wordAlgebra_joint (hf : f ∈ wordAlgebra n b t) :
    ∃ p, jointWordEval t p = f := by
  unfold wordAlgebra at hf
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨a, rfl⟩ := hg
    exact ⟨_, jointWordEval_inr n t a⟩
  | algebraMap r => exact ⟨_, jointWordEval_inl t r⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, funext fun _ => map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p * q, funext fun _ => map_mul _ _ _⟩

/-- Joint specialization preserves homogeneous degree at every word. -/
theorem jointWordEval_homogeneous (t : K) {p : MvPolynomial (Fin n ⊕ Fin b) K}
    (hp : p.IsHomogeneous e) (v : Fin b → Fin n) :
    (jointWordEval t p v).IsHomogeneous e := by
  have hg (i : Fin n ⊕ Fin b) : (wordPoint t v i).IsHomogeneous 1 := by
    cases i with
    | inl k => exact isHomogeneous_X K k
    | inr a => exact wordValue_homogeneous t v a
  simpa only [one_mul, jointWordEval] using hp.aeval (wordPoint t v) hg

/-- Homogeneous component extraction commutes with this substitution. -/
theorem jointWordEval_component (t : K) (p : MvPolynomial (Fin n ⊕ Fin b) K)
    (e : ℕ) (v : Fin b → Fin n) :
    jointWordEval t (homogeneousComponent e p) v = homogeneousComponent e (jointWordEval t p v) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have h : (monomial d c).IsHomogeneous d.degree := isHomogeneous_monomial c rfl
    rw [homogeneousComponent_of_mem h, homogeneousComponent_of_mem (jointWordEval_homogeneous t h v)]
    split <;> simp [jointWordEval]
  | add p q hp hq =>
    simp only [jointWordEval, map_add] at hp hq ⊢
    rw [hp, hq]

/-- The polynomial representative criterion, including words at which the value is zero. -/
theorem wordHomogeneous_iff :
    WordHomogeneous t e f ↔ f ∈ wordAlgebra n b t ∧ ∀ v, (f v).IsHomogeneous e := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨jointWordEval_mem _ _, jointWordEval_homogeneous t hp⟩
  · rintro ⟨hf, h⟩
    obtain ⟨p, rfl⟩ := wordAlgebra_joint hf
    exact ⟨homogeneousComponent e p, homogeneousComponent_isHomogeneous _ _,
      funext fun v => (jointWordEval_component t p e v).trans (homogeneousComponent_eq_self (h v))⟩

end LeanSF.QtKostka
