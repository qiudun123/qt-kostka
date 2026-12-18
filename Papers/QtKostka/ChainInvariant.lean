module

public import Papers.QtKostka.ParabolicChain

/-!
# The unnormalized sum at one new internal index

The terms of the sum are individually eigenvectors for a fixed earlier
generator, except for one consecutive pair. The sum of that pair is an
eigenvector too. For a generator in an earlier block there is no exceptional
pair at all.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {U : Fin (n - 1) → Module.End K V} {t : K} {i m L : ℕ} {v : V}

/-- Sum of the products of lengths zero to L at index m. -/
def parabolicSum (U : Fin (n - 1) → Module.End K V) (m L : ℕ) (v : V) : V :=
  ∑ r ∈ Finset.range (L + 1), parabolicTerm U m v r

/-- The two exceptional terms are isolated without any division or cancellation. -/
theorem fixed_of_pair (A : Module.End K V) (t : K) (f : ℕ → V) {a L : ℕ}
    (ha : a < L) (hp : A (f a + f (a + 1)) = t • (f a + f (a + 1)))
    (h : ∀ r ≤ L, r ≠ a → r ≠ a + 1 → A (f r) = t • f r) :
    A (∑ r ∈ Finset.range (L + 1), f r) = t • ∑ r ∈ Finset.range (L + 1), f r := by
  have h1 : a ∈ Finset.range (L + 1) := Finset.mem_range.mpr (by omega)
  have h2 : a + 1 ∈ (Finset.range (L + 1)).erase a :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ f h1, ← Finset.add_sum_erase _ f h2, ← add_assoc,
    map_add, hp, smul_add t (f a + f (a + 1)), map_sum, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hb, hr'⟩ := Finset.mem_erase.mp hr
  obtain ⟨hc, hd⟩ := Finset.mem_erase.mp hr'
  exact h r (Nat.le_of_lt_succ (Finset.mem_range.mp hd)) hc hb

/-- Within the new block use the quadratic relation for the middle pair. -/
theorem parabolicSum_inside (h : TypeAHecke.Relations n t U) (hm : m < n - 1)
    (hL : L ≤ m + 1) (hi : i ≤ m) (hl : m < i + L)
    (hbefore : i < m → atGenerator U i v = t • v)
    (hafter : m + 1 < i + L → atGenerator U (i - 1) v = t • v) :
    atGenerator U i (parabolicSum U m L v) = t • parabolicSum U m L v := by
  unfold parabolicSum
  apply fixed_of_pair _ _ _ (a := m - i) (by omega)
  · exact parabolicTerm_pair h hm (by omega) v
  · intro r hr ha hb
    by_cases he : i + r < m
    · exact parabolicTerm_before h hm he (hbefore (by omega))
    · exact parabolicTerm_after h hm hi (by omega) (by omega) (hafter (by omega))

/-- The sum preserves invariance at an earlier block. -/
theorem parabolicSum_outside (h : TypeAHecke.Relations n t U) (hm : m < n - 1)
    (hl : i + L < m) (hv : atGenerator U i v = t • v) :
    atGenerator U i (parabolicSum U m L v) = t • parabolicSum U m L v := by
  rw [parabolicSum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have := Finset.mem_range.mp hr
  exact parabolicTerm_before h hm (by omega) hv

/-- Every factor in a summand acts by t on a fixed image in the target. -/
theorem parabolicTerm_image {W : Type*} [AddCommGroup W] [Module K W] (q : V →ₗ[K] W)
    (hv : ∀ i : ℕ, i ≤ m → m < i + L → q (atGenerator U i v) = t • q v)
    (hq : ∀ i : ℕ, i ≤ m → m < i + L → ∀ w, q w = 0 → q (atGenerator U i w) = 0)
    (r : ℕ) (hr : r ≤ L) : q (parabolicTerm U m v r) = t ^ r • q v := by
  induction r with
  | zero => rw [parabolicTerm, pow_zero, one_smul]
  | succ r ih =>
    have h1 : m - r ≤ m := Nat.sub_le _ _
    have h2 : m < m - r + L := by omega
    have hz : q (parabolicTerm U m v r - t ^ r • v) = 0 := by
      rw [map_sub, map_smul, ih (by omega), sub_self]
    have he := hq _ h1 h2 _ hz
    rw [map_sub, map_smul, map_sub, map_smul, hv _ h1 h2, sub_eq_zero] at he
    rw [parabolicTerm, he, pow_succ, mul_smul]

/-- The image of the average is the expected geometric sum times the original image. -/
theorem parabolicSum_image {W : Type*} [AddCommGroup W] [Module K W] (q : V →ₗ[K] W)
    (hv : ∀ i : ℕ, i ≤ m → m < i + L → q (atGenerator U i v) = t • q v)
    (hq : ∀ i : ℕ, i ≤ m → m < i + L → ∀ w, q w = 0 → q (atGenerator U i w) = 0) :
    q (parabolicSum U m L v) = (∑ r ∈ Finset.range (L + 1), t ^ r) • q v := by
  rw [parabolicSum, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun r hr =>
    parabolicTerm_image q hv hq r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))

end LeanSF.QtKostka
