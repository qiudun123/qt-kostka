module

public import Papers.QtKostka.InternalAverage

/-!
# Lifting invariants in the color field

Only geometric sums of length at most n are divided out. At each step
the new vector has exactly the same image, including when that image is
zero. The map need only intertwine the internal generators.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {V W : Type*}
  [AddCommGroup V] [Module (ColorField n) V] [AddCommGroup W] [Module (ColorField n) W]
  {U : Fin (n - 1) → Module.End (ColorField n) V}
  {B : Fin (n - 1) → Module.End (ColorField n) W}
  {w : W}

/-- Adjoin invariance at one new index while leaving the specified image unchanged. -/
theorem fixedBefore_succ (h : TypeAHecke.Relations n (tau n) U)
    (q : V →ₗ[ColorField n] W) (hq : ∀ i, Internal α i → ∀ u, q (U i u) = B i (q u))
    (hw : BlockFixed α (tau n) B w) (m : Fin (n - 1))
    (v : V) (hv : q v = w) (hf : FixedBefore α (tau n) U m.val v) :
    ∃ z, q z = w ∧ FixedBefore α (tau n) U (m.val + 1) z := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  by_cases hm : Internal α m
  · obtain ⟨a, hs, he⟩ := hm
    let L := m.val + 1 - blockStart α a
    have hl : L < n := by
      have := m.isLt
      unfold L
      omega
    let c := ∑ r ∈ Finset.range (L + 1), tau n ^ r
    have hc : c ≠ 0 := hecke_geometric_ne_zero hl
    refine ⟨c⁻¹ • parabolicSum U m.val L v, ?_,
      (parabolicSum_fixedBefore h hs he hf).smul c⁻¹⟩
    have hv' : BlockFixed α (tau n) B (q v) := hv.symm ▸ hw
    have heq : q (parabolicSum U m.val L v) = c • q v := parabolicSum_map q hq he hv'
    rw [map_smul, heq, ← mul_smul, inv_mul_cancel₀ hc, one_smul, hv]
  · refine ⟨v, hv, ?_⟩
    intro i hi hi'
    have hne : i.val ≠ m.val := fun e => hm (Fin.ext e ▸ hi')
    exact hf i (by omega) hi'

/-- Any invariant vector in the image admits an invariant lift. This form
also applies directly to the restriction onto a descent fiber. -/
theorem invariant_lift (h : TypeAHecke.Relations n (tau n) U)
    (q : V →ₗ[ColorField n] W) (hq : ∀ i, Internal α i → ∀ u, q (U i u) = B i (q u))
    (hw : BlockFixed α (tau n) B w) (him : ∃ v, q v = w) :
    ∃ z, q z = w ∧ BlockFixed α (tau n) U z := by
  have aux (r : ℕ) (hr : r ≤ n - 1) : ∃ v, q v = w ∧ FixedBefore α (tau n) U r v := by
    induction r with
    | zero =>
      obtain ⟨v, hv⟩ := him
      exact ⟨v, hv, fun i hi _ => (Nat.not_lt_zero i.val hi).elim⟩
    | succ r ih =>
      obtain ⟨v, hv, hf⟩ := ih (by omega)
      exact fixedBefore_succ h q hq hw ⟨r, hr⟩ v hv hf
  obtain ⟨v, hv, hf⟩ := aux (n - 1) le_rfl
  exact ⟨v, hv, fun i => hf i i.isLt⟩

end LeanSF.QtKostka
