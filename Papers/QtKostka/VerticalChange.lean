module

public import Papers.QtKostka.TComparison

/-!
# The vertical contributions to the t sign change

A negative sign at the chosen position creates one descent there and
removes the descent immediately above if it exists. Record this effect
for arbitrary weights before specializing to arm and leg lengths.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField SignedAlphabet
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ ρ : Nat.Partition n} {k : ℕ} {w : Fin n → Fin k} {u v x : Fin n}

/-- The set consisting of the upper neighbor when it exists. -/
noncomputable def upperBox (μ : Nat.Partition n) (u : Fin n) : Finset (Fin n) :=
  (descentDomain μ).filter fun i => lower μ i = u

/-- The weighted change of the descent set, with no missing top-row term. -/
theorem IsTChoice.descent_change (h : IsTChoice μ w u) (b : Fin n → Bool)
    (hb : b u = false) (f : Fin n → ℕ) :
    (∑ j ∈ descents μ (tRank w (flipSign u b)), f j) + (∑ j ∈ upperBox μ u, f j) =
      (∑ j ∈ descents μ (tRank w b), f j) + f u := by
  have hs : (∑ j ∈ descentDomain μ, if j = u then f j else 0) = f u := by simp [h.domain]
  rw [← hs, descents, descents, upperBox, Finset.sum_filter, Finset.sum_filter,
    Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hl := lt_lower hj
  by_cases hj' : j = u
  · subst j
    simp [tRank_after (flipSign u b) hl h.lower_le, tRank_after b hl h.lower_le,
      flipSign_self, hb, hl.ne']
  by_cases he : lower μ j = u
  · simp [he, h.before (flipSign u b) (hl.trans_eq he), h.before b (hl.trans_eq he),
      flipSign_self, hb, hj']
  simp [tRank_unaffected (w := w) b hj' he hl,he,hj']

/-- A specified upper neighbor is the only one. -/
theorem upperBox_singleton (hx : x ∈ upperBox μ u) : upperBox μ u = {x} := by
  obtain ⟨hx',hxu⟩ := Finset.mem_filter.mp hx
  ext j
  rw [Finset.mem_singleton]
  refine ⟨fun hj => ?_,fun he => he.symm ▸ hx⟩
  obtain ⟨hj,he⟩ := Finset.mem_filter.mp hj
  exact lower_injective hj hx' (he.trans hxu.symm)

/-- The positions obtained by going up exactly one row. -/
theorem mem_upperBox :
    x ∈ upperBox μ u ↔ rowAt μ x = rowAt μ u + 1 ∧ colAt μ x = colAt μ u := by
  rw [upperBox, Finset.mem_filter]
  constructor
  · rintro ⟨hx,rfl⟩
    exact ⟨(lower_spec hx).1.symm,(lower_spec hx).2.symm⟩
  · rintro ⟨hr,hc⟩
    have hd : x ∈ descentDomain μ := mem_descentDomain.mpr (by omega)
    obtain ⟨hr',hc'⟩ := lower_spec hd
    exact ⟨hd,index_ext (by omega) (hc'.trans hc)⟩

end LeanSF.QtKostka
