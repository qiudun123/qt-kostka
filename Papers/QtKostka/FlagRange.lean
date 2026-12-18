module

public import Papers.QtKostka.FlagCoefficients

/-!
# Simultaneous realization of the two flag values

The color choices are made on the disjoint sum of the exponent sets.
This gives one subset of the prescribed columns realizing the required
pair of functions, globally and after restriction to a descent fiber.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {lam μ : Nat.Partition n} {D : Finset (Fin n)} {s : ℤ}

/-- Realize both polynomials at once, using one subset of the allowed columns. -/
theorem flagValues_realize {F G : StandardWord n → ColorField n}
    (hf : F ∈ fillingSpace μ (s-1))
    (hg : G ∈ invariantPolynomials μ s (partitionRow lam.conjugate)) :
    ∃ S ⊆ lowColumns lam s, lowerValues μ S = F ∧ upperValues μ S = G := by
  rw [← blockInvariants_ones μ false (s-1)] at hf
  obtain ⟨a, ha⟩ := exists_block_coefficients (μ := μ) (s := s-1) (onesContent_total n) hf
  obtain ⟨b, hb⟩ := exists_block_coefficients (rows_total lam.conjugate) hg
  obtain ⟨S, hs, _, hc⟩ := realize_coefficients lam s (Sum.elim a b)
  refine ⟨S, hs, ?_, ?_⟩
  · rw [lowerValues_by_index μ hs, ← ha]
    apply Finset.sum_congr rfl
    intro e he
    rw [hc _ ((lowIndices_left e).mpr he)]
    rfl
  · rw [upperValues_by_index μ hs, ← hb]
    apply Finset.sum_congr rfl
    intro e he
    rw [hc _ ((lowIndices_right e).mpr he)]
    rfl

/-- Exact simultaneous range before imposing (82). -/
theorem flagValues_range (lam μ : Nat.Partition n) (s : ℤ)
    (F G : StandardWord n → ColorField n) :
    (∃ S ⊆ lowColumns lam s, lowerValues μ S = F ∧ upperValues μ S = G) ↔
      F ∈ fillingSpace μ (s-1) ∧ G ∈ invariantPolynomials μ s (partitionRow lam.conjugate) := by
  constructor
  · rintro ⟨S, hs, rfl, rfl⟩
    exact flagValues_mem μ hs
  · rintro ⟨hf,hg⟩
    exact flagValues_realize (lam := lam) hf hg

/-- The lower restriction used in Lemma 5.10. -/
noncomputable def lowerRestriction (μ : Nat.Partition n) (D : Finset (Fin n))
    (S : Finset (TableColumn lam)) (T : DescentFiber μ D) : ColorField n :=
  lowerValues μ S T.val

/-- The upper restriction used in Lemma 5.10. -/
noncomputable def upperRestriction (μ : Nat.Partition n) (D : Finset (Fin n))
    (S : Finset (TableColumn lam)) (T : DescentFiber μ D) : ColorField n :=
  upperValues μ S T.val

/-- Condition (82) supplies the vanishing needed for both lifts. -/
theorem flagValues_lift {S : Finset (TableColumn lam)} (h : HigherFlags μ D S) :
    FiberLift true (lowerValues μ S) (lowerRestriction μ D S) ∧
      FiberLift true (upperValues μ S) (upperRestriction μ D S) :=
  ⟨⟨fun T ht => (higherFlags_iff_values.mp h T ht).1, fun _ => rfl⟩,
    ⟨fun T ht => (higherFlags_iff_values.mp h T ht).2, fun _ => rfl⟩⟩

/-- Every permitted restriction belongs to the asserted product of subspaces. -/
theorem flagRestriction_mem {S : Finset (TableColumn lam)}
    (hs : S ⊆ lowColumns lam s) (h : HigherFlags μ D S) :
    lowerRestriction μ D S ∈ lastSpace μ (s-1) D ∧
    upperRestriction μ D S ∈ invariantLast μ s D (partitionRow lam.conjugate) := by
  obtain ⟨hf,hg⟩ := flagValues_mem μ hs
  obtain ⟨hl,hu⟩ := flagValues_lift h
  exact ⟨mem_lastSpace.mpr ⟨_, hf, hl⟩, hu.invariantLast_of_fixed (rows_total _) hg⟩

/-- Every pair in the product of subspaces has a common selection satisfying (82). -/
theorem flagRestriction_realize {f g : DescentFiber μ D → ColorField n}
    (hf : f ∈ lastSpace μ (s-1) D)
    (hg : g ∈ invariantLast μ s D (partitionRow lam.conjugate)) :
    ∃ S ⊆ lowColumns lam s, HigherFlags μ D S ∧
      lowerRestriction μ D S = f ∧ upperRestriction μ D S = g := by
  obtain ⟨F,hF,hz,he⟩ := mem_lastSpace.mp hf
  obtain ⟨G,hG,hz',he'⟩ := invariantLast_lift (rows_total lam.conjugate) hg
  obtain ⟨S,hs,rfl,rfl⟩ := flagValues_realize (lam := lam) hF hG
  exact ⟨S,hs,higherFlags_iff_values.mpr (fun T ht => ⟨hz T ht,hz' T ht⟩),
    funext he, funext he'⟩

/-- Lemma 5.10(3) as a pointwise equivalence of the two sets of pairs. -/
theorem flagRestriction_range (lam μ : Nat.Partition n) (D : Finset (Fin n)) (s : ℤ)
    (f g : DescentFiber μ D → ColorField n) :
    (∃ S ⊆ lowColumns lam s, HigherFlags μ D S ∧
      lowerRestriction μ D S = f ∧ upperRestriction μ D S = g) ↔
    f ∈ lastSpace μ (s-1) D ∧ g ∈ invariantLast μ s D (partitionRow lam.conjugate) := by
  constructor
  · rintro ⟨S,hs,h,rfl,rfl⟩
    exact flagRestriction_mem hs h
  · rintro ⟨hf,hg⟩
    exact flagRestriction_realize (lam := lam) hf hg

end LeanSF.QtKostka
