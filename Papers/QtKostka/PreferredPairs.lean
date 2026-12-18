module

public import Papers.QtKostka.MatchingLevels

/-!
# First matching at padded partition contents

The preferred pairs have the shape specified by the content.
The preferred words are exactly the odd words after restriction
to the occupied alphabet. Both tests are empty for other contents.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ} {d : ℕ} {D : Finset (Fin n)}

/-- The first group of pairs, tested before the two orders are used. -/
def PreferredPair (p : TableauPairs n α) : Prop := PaddedContent p.1 α

/-- The first group of words, with the same oddness test as the incidence algorithm. -/
def PreferredWord (μ : Nat.Partition n) (w : ContentWords n α) : Prop :=
  ∃ (ρ : Nat.Partition n) (h : PaddedContent ρ α), OddFilling (lam := ρ) μ ((padWord h).symm w)

/-- When the content has a shape, the preferred pairs are exactly those of this shape. -/
theorem preferredPair_iff (h : PaddedContent lam α) (p : TableauPairs n α) :
    PreferredPair p ↔ p.1 = lam := by
  unfold PreferredPair
  exact ⟨fun g => g.unique h, fun he => he.symm ▸ h⟩

/-- There is at most one test of oddness to perform. -/
theorem preferredWord_iff (h : PaddedContent lam α) (μ : Nat.Partition n)
    (w : ContentWords n α) :
    PreferredWord μ w ↔ OddFilling (lam := lam) μ ((padWord h).symm w) := by
  refine ⟨?_,fun hw => ⟨lam,h,hw⟩⟩
  rintro ⟨ρ,g,hw⟩
  have he := g.unique h
  subst ρ
  exact hw

/-- Preferred pairs of the given statistics. -/
abbrev FirstPairs (μ : Nat.Partition n) (α : Fin k → ℕ) (d : ℕ) (D : Finset (Fin n)) :=
  {p : PairLevel μ α d D // PreferredPair p.val}

/-- Preferred words of the given statistics. -/
abbrev FirstWords (μ : Nat.Partition n) (α : Fin k → ℕ) (d : ℕ) (D : Finset (Fin n)) :=
  {w : WordLevel μ α d D // PreferredWord μ w.val}

/-- Insert the selected shape into the disjoint union. -/
def putFirstPair (h : PaddedContent lam α) (μ : Nat.Partition n) (d : ℕ) (D : Finset (Fin n)) :
    SSYT lam α × AssignedTableaux lam μ d D → FirstPairs μ α d D :=
  fun x => ⟨(splitPairs μ α d D).symm ⟨lam,x⟩,h⟩

/-- At this shape the separate restrictions on the two tableaux are exhaustive. -/
theorem putFirstPair_bijective (h : PaddedContent lam α) (μ : Nat.Partition n)
    (d : ℕ) (D : Finset (Fin n)) : Function.Bijective (putFirstPair h μ d D) := by
  constructor
  · intro x y he
    have hs := congrArg (fun p : FirstPairs μ α d D => splitPairs μ α d D p.val) he
    change (⟨lam,x⟩ : Σ ρ, SSYT ρ α × AssignedTableaux ρ μ d D) = ⟨lam,y⟩ at hs
    exact eq_of_heq (Sigma.mk.inj hs).2
  · rintro ⟨⟨⟨ρ,S,T⟩,hp⟩,hg⟩
    have he : ρ = lam := PaddedContent.unique hg h
    subst ρ
    exact ⟨(S,⟨⟨T,(Prod.mk.inj hp).1⟩,(Prod.mk.inj hp).2⟩),rfl⟩

end LeanSF.QtKostka
