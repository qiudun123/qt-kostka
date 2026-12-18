module

public import Papers.QtKostka.ChainInvariant

/-!
# Enlarging the invariant part of a block

At a new internal index m, sum over the products going back as far
as the first label of its block. An earlier internal index cannot
straddle the left endpoint of that block, even for weak compositions.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {a : Fin k} {m i : Fin (n - 1)}

/-- Every index whose two letters are between the start of a block and
the new upper letter is internal. -/
theorem internal_between (he : largeLetter m ∈ labelBlock n α a)
    (hl : blockStart α a ≤ i.val) (hi : i.val ≤ m.val) : Internal α i := by
  obtain ⟨_, hr⟩ := mem_labelBlock.mp he
  change m.val + 1 < blockEnd α a at hr
  refine ⟨a, mem_labelBlock.mpr ?_, mem_labelBlock.mpr ?_⟩
  · exact ⟨hl, hi.trans_lt ((Nat.lt_succ_self _).trans hr)⟩
  · change blockStart α a ≤ i.val + 1 ∧ i.val + 1 < blockEnd α a
    omega

/-- An internal index cannot have the first letter of this block as its larger label. -/
theorem internal_not_boundary (he : largeLetter m ∈ labelBlock n α a)
    (hi : Internal α i) : i.val + 1 ≠ blockStart α a := by
  intro h
  obtain ⟨b, hb, hc⟩ := hi
  have hh := mem_labelBlock.mp he
  have h' : largeLetter i ∈ labelBlock n α a := by
    apply mem_labelBlock.mpr
    change blockStart α a ≤ i.val + 1 ∧ i.val + 1 < blockEnd α a
    omega
  have e := labelBlock_unique hc h'
  subst b
  have hl : blockStart α a ≤ i.val := (mem_labelBlock.mp hb).1
  omega

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {U : Fin (n - 1) → Module.End K V} {t : K} {v : V}

/-- Invariance at the internal generators strictly before the given cutoff. -/
def FixedBefore (α : Fin k → ℕ) (t : K) (U : Fin (n - 1) → Module.End K V)
    (r : ℕ) (v : V) : Prop := ∀ i, i.val < r → Internal α i → U i v = t • v

/-- Multiplying by a scalar preserves all existing invariances. -/
theorem FixedBefore.smul {r : ℕ} (h : FixedBefore α t U r v) (c : K) :
    FixedBefore α t U r (c • v) := by
  intro i hi hi'
  rw [map_smul, h i hi hi', smul_comm]

/-- The geometric sum at a new index fixes the new generator and preserves all earlier ones. -/
theorem parabolicSum_fixedBefore (h : TypeAHecke.Relations n t U)
    (hs : smallLetter m ∈ labelBlock n α a) (he : largeLetter m ∈ labelBlock n α a)
    (hv : FixedBefore α t U m.val v) :
    FixedBefore α t U (m.val + 1)
      (parabolicSum U m.val (m.val + 1 - blockStart α a) v) := by
  have hm := m.isLt
  have hstart : blockStart α a ≤ m.val := (mem_labelBlock.mp hs).1
  intro i hi hint
  rw [← atGenerator_val U i]
  have hb (hi' : i.val < m.val) : atGenerator U i.val v = t • v := by
    rw [atGenerator_val]
    exact hv i hi' hint
  have hne := internal_not_boundary he hint
  by_cases hlt : i.val < blockStart α a
  · exact parabolicSum_outside h hm (by omega) (hb (by omega))
  · apply parabolicSum_inside h hm (by omega) (by omega) (by omega) hb
    intro hprev
    let j : Fin (n - 1) := ⟨i.val - 1, by omega⟩
    have hj : j.val = i.val - 1 := rfl
    rw [← hj, atGenerator_val]
    exact hv j (by omega) (internal_between he (by omega) (by omega))

/-- The image calculation for a map carrying internal generators to the corresponding
operators on the target. Only the image of v needs to be invariant. -/
theorem parabolicSum_map {W : Type*} [AddCommGroup W] [Module K W]
    {B : Fin (n - 1) → Module.End K W} (q : V →ₗ[K] W)
    (hq : ∀ i, Internal α i → ∀ u, q (U i u) = B i (q u))
    (he : largeLetter m ∈ labelBlock n α a)
    (hv : BlockFixed α t B (q v)) :
    q (parabolicSum U m.val (m.val + 1 - blockStart α a) v) =
      (∑ r ∈ Finset.range (m.val + 1 - blockStart α a + 1), t ^ r) • q v := by
  have hm := m.isLt
  have h' (j : ℕ) (hj : j ≤ m.val) (hb : m.val < j + (m.val + 1 - blockStart α a)) :
      Internal α (n := n) ⟨j, by omega⟩ := by
    apply internal_between he
    · change blockStart α a ≤ j
      omega
    · exact hj
  apply parabolicSum_image
  · intro j hj hb
    have hi := h' j hj hb
    rw [atGenerator, dite_eq_left (by omega : j < n - 1), hq _ hi]
    exact hv _ hi
  · intro j hj hb u hu
    have hi := h' j hj hb
    rw [atGenerator, dite_eq_left (by omega : j < n - 1), hq _ hi, hu, map_zero]

end LeanSF.QtKostka
