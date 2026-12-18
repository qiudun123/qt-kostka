module

public import Papers.QtKostka.DescentOrder

/-!
# The two restrictions of the polynomial filtration

We impose the vanishing conditions on full polynomial functions before
restricting to a fiber. Their products are supported on that fiber, so
the dot product there can be read in the ambient permutation space.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace

variable {n : ℕ} {μ : Nat.Partition n} {D : Finset (Fin n)} {d : ℤ}

/-- Functions vanishing at every point satisfying a given predicate. -/
def vanishingSpace {K X : Type*} [CommRing K] (P : X → Prop) : Submodule K (X → K) where
  carrier := {f | ∀ x, P x → f x = 0}
  add_mem' := by
    intro f g hf hg x hx
    rw [Pi.add_apply, hf x hx, hg x hx, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro a f hf x hx
    rw [Pi.smul_apply, hf x hx, smul_zero]

/-- Restrict the intersection with the indicated vanishing space to a descent fiber. -/
noncomputable def fiberRestriction {K : Type*} [CommRing K] (μ : Nat.Partition n)
    (D : Finset (Fin n)) (V : Submodule K (StandardWord n → K)) (P : StandardWord n → Prop) :
    Submodule K (DescentFiber μ D → K) :=
  (V ⊓ vanishingSpace P).map (LinearMap.funLeft K K (fun T : DescentFiber μ D => T.val))

/-- The restricted function must have one common lift witnessing both conditions. -/
theorem mem_fiberRestriction {K : Type*} [CommRing K] {V : Submodule K (StandardWord n → K)}
    {P : StandardWord n → Prop} {f : DescentFiber μ D → K} :
    f ∈ fiberRestriction μ D V P ↔
      ∃ F ∈ V, (∀ T, P T → F T = 0) ∧ ∀ T : DescentFiber μ D, F T.val = f T := by
  rw [fiberRestriction, Submodule.mem_map]
  refine exists_congr fun F => ?_
  rw [Submodule.mem_inf, and_assoc, funext_iff]
  rfl

/-- The space F of Definition 3.6. The lift vanishes on all earlier descent words. -/
noncomputable def firstSpace (μ : Nat.Partition n) (d : ℤ) (D : Finset (Fin n)) :
    Submodule (ColorField n) (DescentFiber μ D → ColorField n) :=
  fiberRestriction μ D (fillingSpace μ d) fun T => descentKey (descents μ T) < descentKey D

/-- The space G of Definition 3.6. The lift vanishes on all later descent words. -/
noncomputable def lastSpace (μ : Nat.Partition n) (d : ℤ) (D : Finset (Fin n)) :
    Submodule (ColorField n) (DescentFiber μ D → ColorField n) :=
  fiberRestriction μ D (fillingSpace μ d) fun T => descentKey D < descentKey (descents μ T)

/-- Membership in F is given by restriction of an earlier-vanishing function. -/
theorem mem_firstSpace {f : DescentFiber μ D → ColorField n} :
    f ∈ firstSpace μ d D ↔ ∃ F ∈ fillingSpace μ d,
      (∀ T : StandardWord n, descentKey (descents μ T) < descentKey D → F T = 0) ∧
      ∀ T : DescentFiber μ D, F T.val = f T := mem_fiberRestriction

/-- Membership in G is given by restriction of a later-vanishing function. -/
theorem mem_lastSpace {g : DescentFiber μ D → ColorField n} :
    g ∈ lastSpace μ d D ↔ ∃ G ∈ fillingSpace μ d,
      (∀ T : StandardWord n, descentKey D < descentKey (descents μ T) → G T = 0) ∧
      ∀ T : DescentFiber μ D, G T.val = g T := mem_fiberRestriction

/-- The two restricted spaces are zero at every negative cutoff. -/
theorem fiberSpaces_neg (μ : Nat.Partition n) (D : Finset (Fin n)) (hd : d < 0) :
    firstSpace μ d D = ⊥ ∧ lastSpace μ d D = ⊥ := by
  simp only [firstSpace, lastSpace, fiberRestriction, fillingSpace_neg μ hd, bot_inf_eq,
    Submodule.map_bot, and_self]

/-- Orthogonality of the ambient lifts can be tested on their common fiber. -/
theorem sum_mul_eq_fiberSum {K : Type*} [CommRing K] {F G : StandardWord n → K}
    (hF : ∀ T : StandardWord n, descentKey (descents μ T) < descentKey D → F T = 0)
    (hG : ∀ T : StandardWord n, descentKey D < descentKey (descents μ T) → G T = 0) :
    ∑ T, F T * G T = ∑ T : DescentFiber μ D, F T.val * G T.val := by
  let s := Finset.univ.filter fun T : StandardWord n => descents μ T = D
  have hs : ∀ T, T ∈ s ↔ descents μ T = D := by
    intro T
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Finset.sum_subtype s hs (fun T => F T * G T)]
  symm
  apply Finset.sum_subset (Finset.subset_univ s)
  intro T _ hT
  have he := mt (hs T).mpr hT
  rcases lt_or_gt_of_ne ((descentKey_injective n).ne he) with h | h
  · rw [hF T h, zero_mul]
  · rw [hG T h, mul_zero]

/-- The inclusion in the proof of Corollary 3.9, for all integer degrees. -/
theorem lastSpace_le_orthogonal (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    lastSpace μ ((n.choose 2 : ℤ) - d - 1) D ≤ orthogonal (firstSpace μ d D) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  dsimp only
  intro g hg
  rw [mem_orthogonal]
  intro f hf
  obtain ⟨F, hF, hF0, hf'⟩ := mem_firstSpace.mp hf
  obtain ⟨G, hG, hG0, hg'⟩ := mem_lastSpace.mp hg
  have h := mem_orthogonal.mp (polynomialFunctions_orthogonal (readingValues μ) d hG) F hF
  rw [sum_mul_eq_fiberSum hF0 hG0] at h
  simpa only [hf', hg'] using h

end LeanSF.QtKostka
