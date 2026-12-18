module

public import Papers.QtKostka.WordNewton
public import Papers.QtKostka.WordHomogeneous

/-!
# Extending the prefix family by one letter

The last block uses the content of the indexing prefix. Its argument,
on the other hand, comes from the word at which the function is evaluated.
This distinction is necessary both for vanishing and for spanning.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Polynomial

variable {n b L : ℕ} {y : Fin n → ℤ} {K : Type*} [Field K] {t : K}

/-- The last block as a function on all extended words. -/
noncomputable def lastBlock (b L : ℕ) (y : Fin n → ℤ) (t : K)
    (γ : Fin n → ℕ) (i : Fin n) : WordFn n (b+1) K :=
  aeval (wordCoord n t (Fin.last b)) (blockPolynomial L y t γ i)

/-- The family G of Lemma A.4 indexed by extended words. -/
noncomputable def firstExtension (L : ℕ) (y : Fin n → ℤ) (t : K)
    (F : (Fin b → Fin n) → WordFn n b K) (w : Fin (b+1) → Fin n) : WordFn n (b+1) K :=
  prefixPull n b K (F (dropLastLetter w)) *
    lastBlock b L y t (wordContent (dropLastLetter w)) (w (Fin.last b))

/-- The block is the product of the required linear factors as a function of x. -/
theorem lastBlock_prod (b L : ℕ) (y : Fin n → ℤ) (t : K) (γ : Fin n → ℕ) (i : Fin n) :
    lastBlock b L y t γ i = ∏ k ∈ smallerKeys L y γ i,
      (wordCoord n t (Fin.last b) - fun _ => nextValue t γ k) := by
  unfold lastBlock blockPolynomial
  rw [_root_.map_prod]
  apply Finset.prod_congr rfl
  intro k _
  rw [_root_.map_sub, aeval_X, aeval_C]
  rfl

/-- Evaluation of the last product with a fixed indexing content. -/
theorem lastBlock_apply (L : ℕ) (y : Fin n → ℤ) (t : K) (γ : Fin n → ℕ)
    (i : Fin n) (w : Fin (b+1) → Fin n) :
    lastBlock b L y t γ i w = wordBlock L y t γ i (wordValue t w (Fin.last b)) := by
  rw [lastBlock_prod, Finset.prod_apply]
  rfl

/-- All last blocks lie in the word algebra. -/
theorem lastBlock_mem (b L : ℕ) (y : Fin n → ℤ) (t : K) (γ : Fin n → ℕ) (i : Fin n) :
    lastBlock b L y t γ i ∈ wordAlgebra n (b+1) t := by
  rw [lastBlock_prod]
  exact prod_mem fun k _ => sub_mem (wordCoord_mem _ _ _) (wordConst_mem _ _ _)

/-- The formula for an indexed extension written in terms of ui. -/
theorem firstExtension_snoc (L : ℕ) (y : Fin n → ℤ) (t : K)
    (F : (Fin b → Fin n) → WordFn n b K) (u : Fin b → Fin n) (i : Fin n) :
    firstExtension L y t F (snocWord u i) =
      prefixPull n b K (F u) * lastBlock b L y t (wordContent u) i := by
  rw [firstExtension, dropLastLetter_snoc, snocWord_last]

/-- Evaluating the extension at a possibly different prefix and last letter. -/
theorem firstExtension_eval (L : ℕ) (y : Fin n → ℤ) (t : K)
    (F : (Fin b → Fin n) → WordFn n b K) (u v : Fin b → Fin n) (i j : Fin n) :
    firstExtension L y t F (snocWord u i) (snocWord v j) =
      F u v * wordBlock L y t (wordContent u) i (nextValue t (wordContent v) j) := by
  rw [firstExtension_snoc, Pi.mul_apply, prefixPull_snoc, lastBlock_apply, wordValue_last]

/-- Multiplying by the new block keeps each member in the larger algebra. -/
theorem firstExtension_mem {F : (Fin b → Fin n) → WordFn n b K}
    (hf : ∀ u, F u ∈ wordAlgebra n b t) (L : ℕ) (y : Fin n → ℤ) (w : Fin (b+1) → Fin n) :
    firstExtension L y t F w ∈ wordAlgebra n (b+1) t :=
  mul_mem (prefixPull_mem (hf _)) (lastBlock_mem _ _ _ _ _ _)

/-- The prescribed homogeneous degree is preserved under extension. -/
theorem firstExtension_homogeneous {F : (Fin b → Fin n) → WordFn n b K}
    (hf : ∀ u, WordHomogeneous t (wordDegree L y u) (F u)) (w : Fin (b+1) → Fin n) :
    WordHomogeneous t (wordDegree L y w) (firstExtension L y t F w) := by
  apply wordHomogeneous_iff.mpr
  refine ⟨firstExtension_mem (fun u => (wordHomogeneous_iff.mp (hf u)).1) L y w, ?_⟩
  induction w using snocWord_cases with
  | h u i =>
    intro v
    rw [firstExtension_snoc, Pi.mul_apply, lastBlock_apply, wordDegree_snoc]
    exact ((wordHomogeneous_iff.mp (hf u)).2 (dropLastLetter v)).mul
      (wordBlock_homogeneous _ _ _ _ _ (wordValue_homogeneous _ _ _))

/-- Evaluation on the extended diagonal gives the new diagonal product exactly. -/
theorem firstExtension_diagonal {F : (Fin b → Fin n) → WordFn n b K}
    (hf : ∀ u, F u u = wordDelta L y t u) (w : Fin (b+1) → Fin n) :
    firstExtension L y t F w w = wordDelta L y t w := by
  induction w using snocWord_cases with
  | h u i => rw [firstExtension_eval, hf, wordDelta_snoc]

end LeanSF.QtKostka
