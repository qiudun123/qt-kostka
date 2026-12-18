module

public import Papers.QtKostka.WordReduction
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# The monic family for the last variable

For each fixed prefix the new block polynomials are monic of consecutive
degrees. A triangular change of spanning family works over the coefficient
ring itself. No field structure on that ring is needed.
-/

@[expose] public section

namespace LeanSF.QtKostka

open Polynomial

variable {n L : ℕ} {y : Fin n → ℤ} {γ : Fin n → ℕ} {K : Type*} [Field K]

/-- A strict initial segment omits its own endpoint. -/
theorem smallerKeys_card_lt (L : ℕ) (y : Fin n → ℤ) (γ : Fin n → ℕ) (i : Fin n) :
    (smallerKeys L y γ i).card < n := by
  have h : smallerKeys L y γ i ⊂ Finset.univ :=
    ⟨Finset.subset_univ _, fun h => lt_irrefl _ (mem_smallerKeys.mp (h (Finset.mem_univ i)))⟩
  simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card h

/-- The rank increases whenever the next key increases. -/
theorem smallerKeys_card_mono {i j : Fin n} (h : nextKey L y γ i < nextKey L y γ j) :
    (smallerKeys L y γ i).card < (smallerKeys L y γ j).card := by
  apply Finset.card_lt_card
  exact ⟨fun _ hk => mem_smallerKeys.mpr ((mem_smallerKeys.mp hk).trans h),
    fun hr => lt_irrefl _ (mem_smallerKeys.mp (hr (mem_smallerKeys.mpr h)))⟩

/-- All degrees from zero through n-1 occur once each in a fixed prefix. -/
theorem smallerKeys_card_bijective (L : ℕ) (y : Fin n → ℤ) (γ : Fin n → ℕ) :
    Function.Bijective (fun i => (⟨(smallerKeys L y γ i).card,
      smallerKeys_card_lt L y γ i⟩ : Fin n)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro i j e
  have eq := congrArg Fin.val e
  rcases lt_trichotomy (nextKey L y γ i) (nextKey L y γ j) with h | h | h
  · exact ((smallerKeys_card_mono h).ne eq).elim
  · exact nextKey_injective L y γ h
  · exact ((smallerKeys_card_mono h).ne eq.symm).elim

/-- The monic polynomial whose evaluation supplies the last block of G. -/
noncomputable def blockPolynomial (L : ℕ) (y : Fin n → ℤ) (t : K) (γ : Fin n → ℕ)
    (i : Fin n) : Polynomial (MvPolynomial (Fin n) K) :=
  ∏ k ∈ smallerKeys L y γ i, (X - C (nextValue t γ k))

/-- Each last block is monic. -/
theorem blockPolynomial_monic (L : ℕ) (y : Fin n → ℤ) (t : K) (γ : Fin n → ℕ)
    (i : Fin n) : (blockPolynomial L y t γ i).Monic := monic_prod_X_sub_C _ _

/-- Degree of a last block before substitution. -/
theorem blockPolynomial_degree (L : ℕ) (y : Fin n → ℤ) (t : K) (γ : Fin n → ℕ)
    (i : Fin n) : (blockPolynomial L y t γ i).natDegree = (smallerKeys L y γ i).card :=
  natDegree_finsetProd_X_sub_C_eq_card _ _

section Span

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Expand an evaluated polynomial multiplied by a fixed prefix function. -/
theorem mul_aeval_sum (p : R[X]) (w x : A) :
    w * aeval x p = ∑ e ∈ Finset.range (p.natDegree+1), p.coeff e • (w * x ^ e) := by
  rw [aeval_def, eval₂_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [Algebra.smul_def, mul_left_comm]

/-- Monic elimination works after evaluation and multiplication by a common factor,
even when the resulting elements are linearly dependent. -/
theorem monic_evaluations_span (P : Fin n → R[X]) (hm : ∀ i, (P i).Monic)
    (hb : ∀ i, (P i).natDegree < n)
    (hall : ∀ e < n, ∃ i, (P i).natDegree = e) (w x : A) :
    Submodule.span R (Set.range fun i => w * aeval x (P i)) =
      Submodule.span R (Set.range fun e : Fin n => w * x ^ e.val) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    dsimp only [SetLike.mem_coe]
    rw [mul_aeval_sum]
    apply Submodule.sum_mem
    intro e he
    have h : e < n := lt_of_lt_of_le (Finset.mem_range.mp he) (hb i)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨e, h⟩, rfl⟩)
  · let M := Submodule.span R (Set.range fun i => w * aeval x (P i))
    have h (e : ℕ) (he : e < n) : w * x ^ e ∈ M := by
      induction e using Nat.strong_induction_on with
      | h e ih =>
        obtain ⟨i, hi⟩ := hall e he
        have hlead : (P i).coeff e = 1 := hi ▸ (hm i).coeff_natDegree
        have hmem : w * aeval x (P i) ∈ M := Submodule.subset_span (Set.mem_range_self i)
        rw [mul_aeval_sum, hi, Finset.sum_range_succ, hlead, one_smul] at hmem
        have hu : (∑ a ∈ Finset.range e, (P i).coeff a • (w * x ^ a)) ∈ M := by
          apply M.sum_mem
          intro a ha
          have hlt := Finset.mem_range.mp ha
          exact M.smul_mem _ (ih a hlt (hlt.trans he))
        simpa only [add_sub_cancel_left] using M.sub_mem hmem hu
    exact Submodule.span_le.mpr fun _ ⟨e, he⟩ => he ▸ h e.val e.isLt

end Span

/-- The equality of the two spans for each prefix in Lemma A.4. -/
theorem blockPolynomial_span {A : Type*} [CommRing A] [Algebra (MvPolynomial (Fin n) K) A]
    (L : ℕ) (y : Fin n → ℤ) (t : K) (γ : Fin n → ℕ) (w x : A) :
    Submodule.span (MvPolynomial (Fin n) K) (Set.range fun i =>
      w * aeval x (blockPolynomial L y t γ i)) =
      Submodule.span (MvPolynomial (Fin n) K) (Set.range fun e : Fin n => w * x ^ e.val) := by
  refine monic_evaluations_span _ (blockPolynomial_monic L y t γ) (fun i => ?_) ?_ w x
  · rw [blockPolynomial_degree]
    exact smallerKeys_card_lt _ _ _ _
  · intro e he
    obtain ⟨i, hi⟩ := (smallerKeys_card_bijective L y γ).surjective ⟨e, he⟩
    exact ⟨i, (blockPolynomial_degree _ _ _ _ _).trans (congrArg Fin.val hi)⟩

end LeanSF.QtKostka
