module

public import Papers.QtKostka.NarrowGeometry

/-!
# The two variable letters of the prefix

The set of positions with one of the chosen letters is kept fixed.
Away from internal edges all strict comparisons are unchanged under
any recoloring of those positions.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k} {a b : Fin n}

/-- Occurrences of the two adjacent letters strictly before the cut. -/
def activePrefix (p : Fin n) (i : Fin (k-1)) (w : Fin n → Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun a => a < p ∧ (w a = left i ∨ w a = right i)

/-- Membership separates the position and letter tests. -/
theorem mem_activePrefix :
    a ∈ activePrefix p i w ↔ a < p ∧ (w a = left i ∨ w a = right i) := by
  simp [activePrefix]

/-- Two words agree outside the prefix letters, and the same positions carry these letters. -/
def Recolors (p : Fin n) (i : Fin (k-1)) (w v : Fin n → Fin k) : Prop :=
  activePrefix p i v = activePrefix p i w ∧ ∀ a, a ∉ activePrefix p i w → v a = w a

/-- Either choice of the two adjacent letters stays in the closed interval between them. -/
theorem active_bounds (ha : a ∈ activePrefix p i w) :
    left i ≤ w a ∧ w a ≤ right i := by
  rcases (mem_activePrefix.mp ha).2 with h | h <;> rw [h]
  exacts [⟨le_rfl,(left_lt_right _).le⟩,⟨(left_lt_right _).le,le_rfl⟩]

/-- The suffix statistic is unchanged. -/
theorem Recolors.finalFailure (hv : Recolors p i w v) (h : FinalFailure p i w) :
    FinalFailure p i v :=
  h.congr fun j hj => hv.2 j (fun hg => hj.not_gt (mem_activePrefix.mp hg).1)

/-- A position strictly before the cut outside the active set misses both letters. -/
theorem inactive_ne (h : a ∉ activePrefix p i w) (ha : a < p) :
    w a ≠ left i ∧ w a ≠ right i :=
  ⟨fun e => h (mem_activePrefix.mpr ⟨ha,.inl e⟩),fun e => h (mem_activePrefix.mpr ⟨ha,.inr e⟩)⟩

/-- The earlier endpoint being fixed suffices for a comparison within the prefix. -/
theorem Recolors.fixed_first (hv : Recolors p i w v) (hab : a < b)
    (ha : a ∉ activePrefix p i w) (hb : b ∈ activePrefix p i w) :
    v b < v a ↔ w b < w a := by
  have hh := (inactive_ne ha (hab.trans (mem_activePrefix.mp hb).1)).2
  rw [hv.2 _ ha]
  have h₁ := active_bounds hb
  have h₂ := active_bounds (show b ∈ activePrefix p i v from hv.1.symm ▸ hb)
  have hstep : (right i).val = (left i).val + 1 := rfl
  omega

/-- A fixed later endpoint cannot distinguish the two possible letters at an earlier position. -/
theorem Recolors.fixed_second (hv : Recolors p i w v) (hf : FinalFailure p i w)
    (ha : a ∈ activePrefix p i w) (hb : b ∉ activePrefix p i w)
    (hd : rectangleNumber μ b ≤ rectangleNumber μ a + 2) :
    v b < v a ↔ w b < w a := by
  have hh : w b ≠ left i := by
    rcases lt_or_ge b p with h | h
    · exact (inactive_ne hb h).1
    · exact hf.crossing_ne (mem_activePrefix.mp ha).1 h hd
  rw [hv.2 _ hb]
  have h₁ := active_bounds ha
  have h₂ := active_bounds (show a ∈ activePrefix p i v from hv.1.symm ▸ ha)
  have hstep : (right i).val = (left i).val + 1 := rfl
  omega

/-- All comparisons of interest outside the variable pairs. -/
theorem Recolors.comparison (hv : Recolors p i w v) (hf : FinalFailure p i w)
    (hab : a < b) (hd : rectangleNumber μ b ≤ rectangleNumber μ a + 2)
    (h : ¬(a ∈ activePrefix p i w ∧ b ∈ activePrefix p i w)) :
    v b < v a ↔ w b < w a := by
  by_cases ha : a ∈ activePrefix p i w
  · exact hv.fixed_second hf ha (fun hb => h ⟨ha,hb⟩) hd
  by_cases hb : b ∈ activePrefix p i w
  · exact hv.fixed_first hab ha hb
  rw [hv.2 _ ha,hv.2 _ hb]

end LeanSF.QtKostka
