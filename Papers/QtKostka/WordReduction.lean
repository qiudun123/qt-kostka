module

public import Papers.QtKostka.WordRoots
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Degree reduction in the last word variable

A polynomial in the last coordinate, with coefficients from the prefix
algebra, represents each word function. The simultaneous monic polynomial
of possible last values kills that coordinate. Taking remainders therefore
bounds the exponent by the alphabet size minus one, over the original ring.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Polynomial

variable {n b : ℕ} {K : Type*} [Field K] {t : K}

/-- Coefficients from the prefix algebra viewed in the full function space. -/
noncomputable def prefixMap (n b : ℕ) (t : K) :
    wordAlgebra n b t →+* WordFn n (b+1) K :=
  (wordAlgebra n (b+1) t).val.toRingHom.comp (prefixInclusion n b t)

/-- Substitute the final word coordinate for a univariate indeterminate. -/
noncomputable def extendEval (n b : ℕ) (t : K) :
    Polynomial (wordAlgebra n b t) →+* WordFn n (b+1) K :=
  eval₂RingHom (prefixMap n b t) (wordCoord n t (Fin.last b))

/-- Constants in this univariate evaluation are the old functions. -/
theorem extendEval_C (f : wordAlgebra n b t) :
    extendEval n b t (C f) = prefixPull n b K f.val :=
  eval₂_C _ _

/-- The single new variable is the last coordinate. -/
theorem extendEval_X (n b : ℕ) (t : K) :
    extendEval n b t X = wordCoord n t (Fin.last b) :=
  eval₂_X _ _

/-- The n-ary alphabet is unrestricted and the prefix coefficients can be
arbitrary word functions in their own algebra. -/
theorem exists_extendEval {f : WordFn n (b+1) K} (hf : f ∈ wordAlgebra n (b+1) t) :
    ∃ p, extendEval n b t p = f := by
  unfold wordAlgebra at hf
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨a, rfl⟩ := hg
    induction a using Fin.lastCases with
    | last => exact ⟨X, extendEval_X n b t⟩
    | cast a =>
      refine ⟨C ⟨wordCoord n t a, wordCoord_mem _ _ _⟩, ?_⟩
      exact (extendEval_C _).trans (prefixPull_coord n t a)
  | algebraMap r =>
    refine ⟨C (algebraMap (MvPolynomial (Fin n) K) (wordAlgebra n b t) r), ?_⟩
    rw [extendEval_C]
    rfl
  | add f g _ _ hf hg =>
    obtain ⟨p, rfl⟩ := hf
    obtain ⟨q, rfl⟩ := hg
    exact ⟨p + q, _root_.map_add _ _ _⟩
  | mul f g _ _ hf hg =>
    obtain ⟨p, rfl⟩ := hf
    obtain ⟨q, rfl⟩ := hg
    exact ⟨p * q, _root_.map_mul _ _ _⟩

/-- Specialization at ui evaluates the prefix polynomial at the value of i. -/
theorem extendEval_snoc (p : Polynomial (wordAlgebra n b t)) (v : Fin b → Fin n) (i : Fin n) :
    extendEval n b t p (snocWord v i) =
      (p.map (atWord t v)).eval (nextValue t (wordContent v) i) := by
  let ev := Pi.evalRingHom (fun _ => MvPolynomial (Fin n) K) (snocWord v i)
  have hcomp : ev.comp (prefixMap n b t) = atWord t v :=
    atWord_prefixInclusion t v i
  have hx : ev (wordCoord n t (Fin.last b)) = nextValue t (wordContent v) i :=
    wordValue_last t v i
  change ev (p.eval₂ (prefixMap n b t) (wordCoord n t (Fin.last b))) = _
  rw [hom_eval₂, hcomp, hx, eval₂_eq_eval_map]

/-- The lift of the root polynomial vanishes identically at the last coordinate. -/
theorem extendEval_eq_zero {p : Polynomial (wordAlgebra n b t)}
    (hp : ∀ v, p.map (atWord t v) = letterPolynomial t (wordContent v)) :
    extendEval n b t p = 0 := by
  funext w
  induction w using snocWord_cases with
  | h v i =>
    rw [extendEval_snoc, hp, letterPolynomial_eval]
    rfl

/-- Monic division supplies a representative of degree strictly less than n. -/
theorem exists_extendEval_degree (hn : 0 < n) {f : WordFn n (b+1) K}
    (hf : f ∈ wordAlgebra n (b+1) t) :
    ∃ p, p.natDegree < n ∧ extendEval n b t p = f := by
  obtain ⟨P, hm, hd, hp⟩ := exists_monic_letterPolynomial hn b t
  obtain ⟨p, rfl⟩ := exists_extendEval hf
  have hne : P ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hd
    omega
  refine ⟨p %ₘ P, (natDegree_modByMonic_lt p hm hne).trans_eq hd, ?_⟩
  have h := congrArg (extendEval n b t) (modByMonic_add_div p P)
  rwa [_root_.map_add, _root_.map_mul, extendEval_eq_zero hp, zero_mul, add_zero] at h

/-- The spanning equality for powers of the last coordinate, including both inclusions. -/
theorem wordAlgebra_last_iff (hn : 0 < n) {f : WordFn n (b+1) K} :
    f ∈ wordAlgebra n (b+1) t ↔
      ∃ g : ℕ → wordAlgebra n b t, f = ∑ e ∈ Finset.range n,
        prefixPull n b K (g e).val * wordCoord n t (Fin.last b) ^ e := by
  constructor
  · intro hf
    obtain ⟨p, hdeg, rfl⟩ := exists_extendEval_degree hn hf
    exact ⟨p.coeff, eval₂_eq_sum_range' (prefixMap n b t) hdeg _⟩
  · rintro ⟨g, rfl⟩
    exact sum_mem fun e _ => mul_mem (prefixPull_mem (g e).property) (pow_mem (wordCoord_mem _ _ _) e)

end LeanSF.QtKostka
