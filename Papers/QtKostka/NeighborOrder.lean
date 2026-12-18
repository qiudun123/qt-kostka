module

public import Papers.QtKostka.WordLinear
public import Mathlib.Logic.Equiv.Basic

/-!
# Neighboring words in a finite order

An injective key represents a list of all words in increasing order.
Two keys are consecutive precisely when each word strictly before the
second is at most the first. Swapping them changes just one unordered pair.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {W D : Type*} [LinearOrder D] {k : W → D} {v w : W}

/-- The two words are neighbors, in the indicated order. -/
def KeyNeighbors (k : W → D) (v w : W) : Prop :=
  k v < k w ∧ ∀ u, k u < k w → k u ≤ k v

/-- A neighbor pair has distinct endpoints. -/
theorem KeyNeighbors.ne (h : KeyNeighbors k v w) : v ≠ w :=
  fun e => h.1.ne (congrArg _ e)

/-- The same words precede both neighbors, except for the first neighbor itself. -/
theorem KeyNeighbors.before (h : KeyNeighbors k v w) (hk : Function.Injective k)
    {u : W} (hu : u ≠ v) : k u < k w ↔ k u < k v :=
  ⟨fun he => (h.2 _ he).lt_of_ne (hk.ne hu), fun he => he.trans h.1⟩

/-- The same words follow both neighbors, except for the second neighbor itself. -/
theorem KeyNeighbors.after (h : KeyNeighbors k v w) (hk : Function.Injective k)
    {u : W} (hu : u ≠ w) : k v < k u ↔ k w < k u := by
  refine ⟨fun he => ?_, fun he => h.1.trans he⟩
  exact lt_of_le_of_ne (le_of_not_gt fun hl => he.not_ge (h.2 u hl)) (hk.ne hu.symm)

variable [DecidableEq W]

/-- Reassign the two ranks, leaving every other rank unchanged. -/
def swapKey (k : W → D) (v w : W) : W → D := k ∘ Equiv.swap v w

/-- Swapping two ranks again gives an injective key. -/
theorem swapKey_injective {E : Type*} {j : W → E} (hk : Function.Injective j) (v w : W) :
    Function.Injective (swapKey j v w) := hk.comp (Equiv.swap v w).injective

/-- The two swapped endpoints are now in the opposite order. -/
theorem KeyNeighbors.swap_lt (h : KeyNeighbors k v w) :
    swapKey k v w w < swapKey k v w v := by
  simpa only [swapKey, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using h.1

/-- The exact comparison rule after an adjacent interchange. -/
theorem KeyNeighbors.swap_iff (h : KeyNeighbors k v w) (hk : Function.Injective k) (a b : W) :
    swapKey k v w a < swapKey k v w b ↔
      (a = w ∧ b = v) ∨ (k a < k b ∧ ¬ (a = v ∧ b = w)) := by
  have hv : swapKey k v w v = k w := by simp [swapKey]
  have hw : swapKey k v w w = k v := by simp [swapKey]
  have hu (u : W) (huv : u ≠ v) (huw : u ≠ w) : swapKey k v w u = k u :=
    congrArg k (Equiv.swap_apply_of_ne_of_ne huv huw)
  have hvw := h.ne
  by_cases av : a = v
  · subst a
    by_cases bw : b = w
    · subst b
      simp [hv, hw, hvw, h.1.not_gt]
    by_cases bv : b = v
    · subst b
      simp [hvw]
    simp only [hv, hu b bv bw, hvw, false_and, false_or, bw, and_false, not_false_eq_true,
      and_true, h.after hk bw]
  by_cases aw : a = w
  · subst a
    by_cases bv : b = v
    · subst b
      simp [hw, hv, h.1]
    by_cases bw : b = w
    · subst b
      simp [hvw.symm]
    simp [hw, hu b bv bw, hvw.symm, bv, h.after hk bw]
  rw [hu a av aw]
  by_cases bv : b = v
  · subst b
    simp [hv, aw, av, h.before hk av]
  by_cases bw : b = w
  · subst b
    simp [hw, aw, av, h.before hk av]
  simp [hu b bv bw, av, aw]

end LeanSF.QtKostka
