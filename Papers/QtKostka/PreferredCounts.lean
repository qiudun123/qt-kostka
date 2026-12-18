module

public import Papers.QtKostka.PreferredPairs

/-!
# Equal lengths in the two stages of the matching

Identify the preferred words with the odd descent fiber and the
preferred pairs with the tableaux at the padded shape. The equalities
for the remaining lists follow by subtracting these same cardinalities.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ} {d : ℕ} {D : Finset (Fin n)}

/-- Restrict an original odd word to its statistics and then enlarge the alphabet. -/
def firstWordsEquiv (h : PaddedContent lam α) (μ : Nat.Partition n)
    (d : ℕ) (D : Finset (Fin n)) :
    ↥(exactOdd lam μ d D) ≃ FirstWords μ α d D where
  toFun x := by
    have hx := mem_exactOdd.mp x.property
    refine ⟨⟨padWord h x.val.val, Prod.ext ?_ ?_⟩, (preferredWord_iff h μ _).mpr ?_⟩
    · exact (degree_padWord h μ _).trans hx.1
    · exact (descents_padWord h μ _).trans x.val.property
    · exact hx.2
  invFun x := by
    let w := (padWord h).symm x.val.val
    have hd := (degree_padWord h μ w).symm.trans (Prod.mk.inj x.val.property).1
    have hs := (descents_padWord h μ w).symm.trans (Prod.mk.inj x.val.property).2
    exact ⟨⟨w,hs⟩,mem_exactOdd.mpr ⟨hd,(preferredWord_iff h μ _).mp x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Preferred pairs and words have equal sizes, including when no partition occurs. -/
theorem firstLevel_card (μ : Nat.Partition n) (α : Fin k → ℕ)
    (d : ℕ) (D : Finset (Fin n)) :
    Fintype.card (FirstPairs μ α d D) = Fintype.card (FirstWords μ α d D) := by
  by_cases he : ∃ lam : Nat.Partition n, PaddedContent lam α
  · obtain ⟨lam,h⟩ := he
    rw [← Fintype.card_congr (Equiv.ofBijective _ (putFirstPair_bijective h μ d D)),
      ← Fintype.card_congr (firstWordsEquiv h μ d D), Fintype.card_prod,
      paddedTableau_card h, one_mul, assignedTableaux_card, Fintype.card_coe]
  · have hp : IsEmpty (FirstPairs μ α d D) := ⟨fun p => he ⟨p.val.val.1,p.property⟩⟩
    have hw : IsEmpty (FirstWords μ α d D) := ⟨fun w => by
      obtain ⟨lam,h,_⟩ := w.property
      exact he ⟨lam,h⟩⟩
    rw [Fintype.card_eq_zero, Fintype.card_eq_zero]

/-- Remaining pairs after the first matching. -/
abbrev LastPairs (μ : Nat.Partition n) (α : Fin k → ℕ) (d : ℕ) (D : Finset (Fin n)) :=
  {p : PairLevel μ α d D // ¬PreferredPair p.val}

/-- Remaining words after matching all the odd words, if applicable. -/
abbrev LastWords (μ : Nat.Partition n) (α : Fin k → ℕ) (d : ℕ) (D : Finset (Fin n)) :=
  {w : WordLevel μ α d D // ¬PreferredWord μ w.val}

/-- The remaining lists have equal length. -/
theorem lastLevel_card (μ : Nat.Partition n) (hα : IsWeakComposition n α)
    (d : ℕ) (D : Finset (Fin n)) :
    Fintype.card (LastPairs μ α d D) = Fintype.card (LastWords μ α d D) := by
  unfold LastPairs LastWords
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
    matchLevel_card μ hα d D, firstLevel_card μ α d D]

end LeanSF.QtKostka
