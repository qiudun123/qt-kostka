module

public import Papers.QtKostka.TableauBijection

/-!
# The two boundary cases of the ordered matching

When the weak content is a padded partition, the first lists have the
stated common size. Otherwise all pairs and all words enter the second
list, whose order is exactly the three-component key.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- A single shape contributes the indicated product of multiplicities. -/
theorem matching_shape_card (lam μ : Nat.Partition n) (α : Fin k → ℕ) (d : ℕ)
    (D : Finset (Fin n)) :
    Fintype.card (SSYT lam α × AssignedTableaux lam μ d D) =
      kostkaCount lam α * (exactOdd lam μ d D).card := by
  rw [Fintype.card_prod, assignedTableaux_card]
  rfl

/-- The common length of the sublists that are removed. -/
theorem preferred_sizes (h : PaddedContent lam α) (μ : Nat.Partition n) (d : ℕ)
    (D : Finset (Fin n)) :
    Fintype.card (FirstPairs μ α d D) = (exactOdd lam μ d D).card ∧
    Fintype.card (FirstWords μ α d D) = (exactOdd lam μ d D).card := by
  rw [firstLevel_card]
  have he := (Fintype.card_congr (firstWordsEquiv h μ d D)).symm
  rw [Fintype.card_coe] at he
  exact ⟨he,he⟩

/-- With no padded partition the first list on each side is empty. -/
theorem no_preferred (h : ¬ ∃ lam : Nat.Partition n, PaddedContent lam α)
    (μ : Nat.Partition n) :
    (∀ p : TableauPairs n α, ¬ PreferredPair p) ∧
    (∀ w : ContentWords n α, ¬ PreferredWord μ w) :=
  ⟨fun p hp => h ⟨p.1,hp⟩, fun _ ⟨ν,hν,_⟩ => h ⟨ν,hν⟩⟩

/-- All matches in a fiber are in key order for nonpartition content. -/
theorem tableauMatch_lt_of_unpadded (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (h : ¬ ∃ lam : Nat.Partition n, PaddedContent lam α)
    (p q : TableauPairs n α) (hs : pairStat μ p = pairStat μ q) :
    fillingKey μ (standardize (tableauMatch μ hα p).val) <
      fillingKey μ (standardize (tableauMatch μ hα q).val) ↔ pairKey p < pairKey q := by
  have hn := (no_preferred h μ).1
  exact tableauMatch_lt μ hα p q hs (iff_of_false (hn p) (hn q))

/-- Distinct pairs of statistics index disjoint fibers on the two sides. -/
theorem matching_disjoint (μ : Nat.Partition n) (α : Fin k → ℕ)
    {r s : ℕ × Finset (Fin n)} (h : r ≠ s) :
    Disjoint {p : TableauPairs n α | pairStat μ p = r} {p | pairStat μ p = s} ∧
    Disjoint {w : ContentWords n α | wordStat μ w = r} {w | wordStat μ w = s} :=
  ⟨Set.disjoint_left.mpr fun _ h₁ h₂ => h (Eq.trans (Eq.symm h₁) h₂),
    Set.disjoint_left.mpr fun _ h₁ h₂ => h (Eq.trans (Eq.symm h₁) h₂)⟩


end LeanSF.QtKostka
