module

public import Papers.QtKostka.OrbitInterpolation
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Algebra.BigOperators.Fin

/-!
# Artin monomials on the permutation orbit

The exponents at the zero-based index i are strictly smaller than n-i.
Every delta product is in their span and the count equals the size of
the orbit. We construct a basis with exactly these evaluation vectors.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial Module Submodule

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K}

/-- The original staircase of allowed powers. -/
abbrev ArtinExponent (n : ℕ) := (i : Fin n) → Fin (n - i.val)

/-- There are n factorial exponent choices. -/
theorem card_artinExponent (n : ℕ) : Fintype.card (ArtinExponent n) = n.factorial := by
  simp only [ArtinExponent, Fintype.card_pi, Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Nat.factorial_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub, ih]

/-- A single monomial evaluated on all permutations of the position values. -/
noncomputable def artinMonomial (x : Fin n → K) (e : ArtinExponent n) (T : StandardWord n) : K :=
  ∏ i, wordCoordinates x T i ^ (e i).val

/-- The support of each delta polynomial is contained in the staircase of exponents. -/
theorem orbitDelta_in_artinSpan (x : Fin n → K) (T : StandardWord n) :
    evaluateWords x (orbitDelta x T) ∈ span K (Set.range (artinMonomial x)) := by
  let p := orbitDelta x T
  have h : evaluateWords x p =
      ∑ e ∈ p.support, p.coeff e • (fun S : StandardWord n =>
        ∏ i, wordCoordinates x S i ^ e i) := by
    funext S
    rw [evaluateWords_apply, eval_eq', Finset.sum_apply]
    rfl
  rw [show evaluateWords x (orbitDelta x T) = _ from h]
  refine Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _ (subset_span ?_)
  let a : ArtinExponent n := fun i =>
    ⟨e i, (monomial_le_degreeOf i he).trans_lt (orbitDelta_degreeOf x T i)⟩
  exact ⟨a, rfl⟩

/-- Expansion of an arbitrary function by the delta products. -/
theorem artinMonomial_spans (hx : Function.Injective x) :
    ⊤ ≤ span K (Set.range (artinMonomial x)) := by
  intro f _
  have h : f = ∑ T, f T • evaluateWords x (orbitDelta x T) := by
    funext S
    simp [Finset.sum_apply, orbitDelta_value hx]
  rw [h]
  exact Submodule.sum_mem _ fun T _ =>
    Submodule.smul_mem _ _ (orbitDelta_in_artinSpan x T)

/-- A basis of the full function space indexed by the Artin staircase. -/
noncomputable def artinBasis (hx : Function.Injective x) :
    Basis (ArtinExponent n) K (StandardWord n → K) :=
  basisOfTopLeSpanOfCardEqFinrank (artinMonomial x) (artinMonomial_spans hx) (by
    rw [card_artinExponent, Module.finrank_pi, Fintype.card_perm, Fintype.card_fin])

/-- The basis vectors are the unmodified monomial evaluations. -/
theorem artinBasis_apply (hx : Function.Injective x) (e : ArtinExponent n) (T : StandardWord n) :
    artinBasis hx e T = ∏ i, wordCoordinates x T i ^ (e i).val := by
  rw [artinBasis, coe_basisOfTopLeSpanOfCardEqFinrank]
  rfl

/-- In the paper the position values are the powers indexed by the box labels. -/
noncomputable def fillingArtinBasis (μ : Nat.Partition n) :
    Basis (ArtinExponent n) (ColorField n) (StandardWord n → ColorField n) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact artinBasis (x := readingValues μ) ((boxValue_injective μ).comp (reading μ).injective)

/-- Specialization of the basis to the coordinates of formula (25). -/
theorem fillingArtinBasis_apply (μ : Nat.Partition n) (e : ArtinExponent n) (T : StandardWord n) :
    fillingArtinBasis μ e T = ∏ i, coordinates μ T i ^ (e i).val := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact artinBasis_apply (x := readingValues μ)
    ((boxValue_injective μ).comp (reading μ).injective) e T

end LeanSF.QtKostka
