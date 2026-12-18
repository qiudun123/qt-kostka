module

public import Papers.QtKostka.WordSpan
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Triangular evaluation over a domain

The first nonzero coefficient of a linear combination forces a nonzero
value at that same index. This proves independence, and identifies the
possible values of a combination vanishing on a strict initial segment.
-/

@[expose] public section

namespace LeanSF.QtKostka

section Triangular

variable {W D R : Type*} [Fintype W] [LinearOrder D] [CommRing R]
  {k : W → D} {G : W → W → R} {c : W → R}

/-- When all earlier coefficients vanish, only the diagonal term survives. -/
theorem triangular_value (hk : Function.Injective k)
    (hg : ∀ u v, k v < k u → G u v = 0) (w : W)
    (hc : ∀ v, k v < k w → c v = 0) :
    (∑ u, c u • G u) w = c w * G w w := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem w (Finset.mem_univ _)]
  · rfl
  · intro u _ hu
    rcases (hk.ne hu).lt_or_gt with h | h
    · rw [hc u h, zero_smul]; rfl
    · rw [Pi.smul_apply, hg u w h, smul_zero]

variable [IsDomain R]

/-- On any downward closed segment, zero values force zero coefficients. -/
theorem triangular_coeff_zero (hk : Function.Injective k)
    (hg : ∀ u v, k v < k u → G u v = 0) (hd : ∀ u, G u u ≠ 0)
    (p : W → Prop) (hp : ∀ u v, k v < k u → p u → p v)
    (hz : ∀ w, p w → (∑ u, c u • G u) w = 0) :
    ∀ w, p w → c w = 0 := by
  classical
  intro w hw
  by_contra h
  let s := Finset.univ.filter fun u => p u ∧ c u ≠ 0
  have hs : s.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, h⟩⟩
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s k hs
  obtain ⟨hpa, hca⟩ := (Finset.mem_filter.mp ha).2
  have hprev (u : W) (hu : k u < k a) : c u = 0 := by
    by_contra hcu
    exact hu.not_ge (hmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp a u hu hpa, hcu⟩))
  exact mul_ne_zero hca (hd a) ((triangular_value hk hg a hprev).symm.trans (hz a hpa))

/-- Triangularity with nonzero diagonal gives linear independence over R. -/
theorem triangular_independent (hk : Function.Injective k)
    (hg : ∀ u v, k v < k u → G u v = 0) (hd : ∀ u, G u u ≠ 0) :
    LinearIndependent R G := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc w
  exact triangular_coeff_zero (c := c) hk hg hd (fun _ => True)
    (fun _ _ _ _ => trivial) (fun u _ => congrFun hc u) w trivial

/-- If all earlier evaluations vanish, the diagonal divides the current value. -/
theorem triangular_dvd (hk : Function.Injective k)
    (hg : ∀ u v, k v < k u → G u v = 0) (hd : ∀ u, G u u ≠ 0)
    {f : W → R} (hf : f ∈ Submodule.span R (Set.range G)) (w : W)
    (hz : ∀ u, k u < k w → f u = 0) : G w w ∣ f w := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hf
  have hc := triangular_coeff_zero (c := c) hk hg hd (fun u => k u < k w)
    (fun _ _ h h' => h.trans h') hz
  exact ⟨c w, (triangular_value hk hg w hc).trans (mul_comm _ _)⟩

end Triangular

/-- A basis of the actual word algebra, expressed in the ambient function module. -/
def IsWordBasis {n b : ℕ} {K : Type*} [Field K] (t : K)
    (F : (Fin b → Fin n) → WordFn n b K) : Prop :=
  LinearIndependent (MvPolynomial (Fin n) K) F ∧
    Submodule.span (MvPolynomial (Fin n) K) (Set.range F) = (wordAlgebra n b t).toSubmodule

/-- The normalization and vanishing conditions for a basis in a specified order. -/
def WordTriangular {n b : ℕ} {K D : Type*} [Field K] [LinearOrder D]
    (L : ℕ) (y : Fin n → ℤ) (t : K) (k : (Fin b → Fin n) → D)
    (F : (Fin b → Fin n) → WordFn n b K) : Prop :=
  (∀ u, WordHomogeneous t (wordDegree L y u) (F u)) ∧
    (∀ u, F u u = wordDelta L y t u) ∧ (∀ u v, k v < k u → F u v = 0)

end LeanSF.QtKostka
