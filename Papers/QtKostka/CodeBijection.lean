module

public import Papers.QtKostka.Admissible

/-!
# A bijection between admissible sequences and fixed-content words

Invert the Artin code on the whole symmetric group, then use the
monotonicity of its digits on each label block. This proves equality
of the two sizes and identifies the exponent sum with ordinary inversions.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- A permutation with admissible digits already has increasing occurrences. -/
theorem increasing_of_admissible {T : StandardWord n} {w : Fin n → Fin k}
    (h : IsRefinement α w T) (he : IsAdmissible α (artinPowers (artinCode T))) :
    IncreasingOccurrences w T := by
  intro i j hij hw
  have hne := T.injective.ne hij.ne
  apply lt_of_not_ge
  intro hg
  have ht := lt_of_le_of_ne hg hne.symm
  have hi := refinement_iff_mem.mp h i
  have hj := refinement_iff_mem.mp h j
  rw [hw] at hi
  have hh := (he (w j)).1 hj hi ht.le
  exact (artinCode_reverse (T := T) ht (by simpa only [Equiv.symm_apply_apply] using hij)).not_ge hh

/-- Encoding a fixed-content word uses its unique increasing refinement. -/
noncomputable def contentCode (w : ContentWords n α) : Admissible n α :=
  ⟨artinCode (standardize w.val), standardize_admissible w.property⟩

/-- Equality of code vectors on the same content recovers the actual word. -/
theorem contentCode_injective (n : ℕ) (α : Fin k → ℕ) :
    Function.Injective (contentCode (n := n) (α := α)) := by
  intro w v h
  exact standardize_injective n α (artinCode_injective n (congrArg Subtype.val h))

/-- Every vector allowed by the block inequalities is reached. -/
theorem contentCode_surjective (hα : IsWeakComposition n α) :
    Function.Surjective (contentCode (n := n) (α := α)) := by
  intro e
  obtain ⟨T, he⟩ := (artinCode_bijective n).surjective e.val
  have ha := e.property
  rw [← he] at ha
  have hw := underlyingWord_content hα T
  have hr := underlyingWord_refines hα T
  have ht := (standardize_unique hw T).mp ⟨hr, increasing_of_admissible hr ha⟩
  refine ⟨⟨underlyingWord hα T, hw⟩, Subtype.ext ?_⟩
  change artinCode (standardize (underlyingWord hα T)) = e.val
  rw [← ht, he]

/-- The finite sets in the two counts of (53) have equal total cardinality. -/
noncomputable def contentCodeEquiv (hα : IsWeakComposition n α) :
    ContentWords n α ≃ Admissible n α :=
  Equiv.ofBijective contentCode ⟨contentCode_injective n α, contentCode_surjective hα⟩

/-- Equality of total counts, including when n is zero. -/
theorem card_admissible_eq_words (hα : IsWeakComposition n α) :
    Fintype.card (Admissible n α) = Fintype.card (ContentWords n α) :=
  Fintype.card_congr (contentCodeEquiv hα).symm

/-- Ordinary inversions in a reading word, with no restriction to attacking pairs. -/
def ordinaryInversions {A : Type*} [LinearOrder A] (w : Fin n → A) : ℕ :=
  ((positionPairs n).filter fun p => w p.2 < w p.1).card

/-- Sum by the smaller entry's position in the inversion pair. -/
theorem ordinaryInversions_sum {A : Type*} [LinearOrder A] (w : Fin n → A) :
    ordinaryInversions w = ∑ j : Fin n, ∑ i : Fin n,
      if i < j ∧ w j < w i then 1 else 0 := by
  rw [ordinaryInversions, positionPairs, Finset.filter_filter, Finset.card_filter, Finset.sum_product,
    Finset.sum_comm]

/-- The sum of the digits of a permutation is its ordinary inversion number. -/
theorem artinCode_weight (T : StandardWord n) :
    exponentSum (artinPowers (artinCode T)) = ordinaryInversions T := by
  rw [ordinaryInversions_sum, exponentSum, ← Equiv.sum_comp T (fun i => artinPowers (artinCode T) i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (largerBefore T (T j)).card = _
  have hu : Finset.Ioi (T j) = Finset.univ.filter (fun u => T j < u) := by
    ext u
    simp
  rw [largerBefore, hu, Finset.filter_filter, Finset.card_filter]
  symm
  apply Fintype.sum_equiv T
  intro i
  simp only [Equiv.symm_apply_apply, and_comm]

/-- Increasing standardization does not add an ordinary inversion. -/
theorem standardize_ordinaryInversions (w : Fin n → Fin k) :
    ordinaryInversions (standardize w) = ordinaryInversions w := by
  rw [ordinaryInversions_sum, ordinaryInversions_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i < j
  · simp [standardize_lt, h, h.not_gt]
  · simp [h]

/-- The code bijection preserves the stated ordinary inversion weight. -/
theorem contentCode_weight (w : ContentWords n α) :
    admissibleWeight (contentCode w) = ordinaryInversions w.val :=
  (artinCode_weight (standardize w.val)).trans (standardize_ordinaryInversions w.val)

end LeanSF.QtKostka
