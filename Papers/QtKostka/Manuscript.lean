module

public import Papers.QtKostka.Coordinates
public import Papers.QtKostka.Standardization
public import Papers.QtKostka.EarlierWords
public import Papers.QtKostka.UniversalSorting
public import Papers.QtKostka.RowColumnRanks
public import Papers.QtKostka.KostkaOrder
public import Papers.QtKostka.PrincipalEvaluation
public import Papers.QtKostka.NumberBoxes

/-!
# Explicit statements for the expanded arguments

The swap cancellation works on any invariant set. The sorting statements
record the product and each of the ranks separately. The final construction
selects a witness in each of the two cases of the filling order.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke Module
open scoped Classical

/-- Lemma 3.8(1), including the empty set and every swap-closed subset. -/
def EqualExponentsSum : Prop :=
  ∀ (n : ℕ) (μ : Nat.Partition n) (e : Fin n → ℕ) (i j : Fin n), i < j → e i = e j →
    ∀ Γ : Finset (StandardWord n), (∀ T ∈ Γ, switchLetters i j T ∈ Γ) →
      (∑ T ∈ Γ, ∏ a, coordinates μ T a ^ e a) = 0

/-- Restrict the fixed-point-free involution to the given set of fillings. -/
theorem equalExponentsSum : EqualExponentsSum := by
  intro n μ e i j hij he Γ hΓ
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  apply Finset.sum_involution (fun T _ => switchLetters i j T)
  · intro T _
    simp only [coordinates]
    rw [monomial_switch (readingValues μ) T e he]
    exact CharTwo.add_self_eq_zero _
  · exact fun T _ _ => switchLetters_ne hij.ne T
  · exact hΓ
  · exact fun T _ => switchLetters_twice i j T

/-- The two assertions of Lemma 3.8. -/
def OrbitOrthogonality : Prop := EqualExponentsSum ∧ GlobalOrthogonality

/-- Cancellation on invariant subsets and orthogonality at complementary degrees. -/
theorem orbitOrthogonality : OrbitOrthogonality := ⟨equalExponentsSum, globalOrthogonality⟩

/-- The additional descents of a refinement are exactly the descents at ties. -/
theorem refinement_descents_exact {n k : ℕ} (μ : Nat.Partition n) {α : Fin k → ℕ}
    {w : Fin n → Fin k} {T : StandardWord n} (h : IsRefinement α w T) :
    descents μ T = descents μ w ∪ (descentDomain μ).filter fun i =>
      w i = w (lower μ i) ∧ T (lower μ i) < T i := by
  ext i
  rw [Finset.mem_union]
  constructor
  · intro hi
    obtain ⟨hd, hle⟩ := Finset.mem_filter.mp ((refinement_descents μ h).2 hi)
    rcases lt_or_eq_of_le hle with hl | he
    · exact Or.inl (Finset.mem_filter.mpr ⟨hd, hl⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hd, he.symm, (Finset.mem_filter.mp hi).2⟩)
  · rintro (hu | hv)
    · exact (refinement_descents μ h).1 hu
    · obtain ⟨hd, _, hlt⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hd, hlt⟩

/-- Claim 5.4.1, with the length equality certifying reducedness. -/
def SortingClaim : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    rowPermutation (columnWord lam) = (rowPermutation (sortingWord lam)).symm ∧
    rowPermutation (columnWord lam) = swapPermutation n (sortingSteps lam).reverse ∧
    ordinaryInversions (rowPermutation (columnWord lam)) = (sortingSteps lam).length

/-- Reversing the adjacent swaps gives the reduced product for the column word. -/
theorem sortingClaim : SortingClaim := by
  intro n lam
  exact ⟨rowPermutation_inverse lam, (sortingSteps_products lam).2.symm,
    (sortingSteps_length lam).2.1.symm⟩

/-- The permutation, Specht and arbitrary module cases in Theorem 5.4. -/
def SortingRanks.{u} : Prop :=
  (∀ (n : ℕ) (lam : Nat.Partition n),
    finrank (ColorField n) (LinearMap.range (partitionSortingMap lam (tau n)
      (permutationOperators n (partitionRow lam)))) = 1) ∧
  (∀ (n : ℕ) (lam μ : Nat.Partition n),
    finrank (ColorField n) (LinearMap.range (partitionSortingMap lam (tau n)
      (spechtOperators μ))) = if μ = lam then 1 else 0) ∧ SortingRank.{u}

/-- All three ranks, using the actual sorting map. -/
theorem sortingRanks : SortingRanks := by
  refine ⟨fun _ lam => rank_partitionSortingMap_permutation lam, ?_, sortingRank⟩
  intro n lam μ
  split
  · next h => subst μ; exact sortingRank_self lam
  · next h => exact sortingRank_off h

/-- Lemma A.10 with the actual witness specified in each case. -/
def EarlierConstruction : Prop :=
  ∀ {n : ℕ} (μ : Nat.Partition n) (T S : StandardWord n), fillingKey μ S < fillingKey μ T →
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    ∃ v : Fin n → Fin n,
      WordBefore (width μ) (segmentOffsets μ (descents μ T)) v (fillingWord μ T) ∧
      (∀ a, segmentEval μ (wordValue (tau n) v a) = coordinates μ S a) ∧
      (descents μ S = descents μ T → v = fillingWord μ S) ∧
      (descentKey (descents μ S) < descentKey (descents μ T) →
        ∃ i, (∀ j, j < i → (j ∈ descents μ S ↔ j ∈ descents μ T)) ∧
          i ∉ descents μ S ∧ i ∈ descents μ T ∧
          ∀ j, v (S j) = if j < lower μ i then segmentTop μ (descents μ T) j
            else if j = lower μ i then segmentTop μ (descents μ T) i else j)

/-- Select replacement cuts at the first difference, or keep the original cuts. -/
theorem earlierConstruction : EarlierConstruction := by
  intro n μ T S h
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  rcases (fillingKey_lt_iff μ S T).mp h with hd | ⟨he, hp⟩
  · obtain ⟨i, hi, hn, hm⟩ := descentKey_lt_iff.mp hd
    have hs := subset_replacementCuts hi hn
    refine ⟨segmentWord μ (replacementCuts (descents μ T) i) S, replacement_word_before hm hs,
      segmentEval_wordValue hs, fun e => (hd.ne (congrArg descentKey e)).elim,
      fun _ => ⟨i, hi, hn, hm, ?_⟩⟩
    intro j
    rw [segmentWord_apply]
    exact replacement_letter ((descents_subset μ T).1 hm) _ j
  · have hs : descents μ S ⊆ descents μ T := he.subset
    refine ⟨segmentWord μ (descents μ T) S, earlier_segmentWord hs (Finset.Subset.refl _) hp,
      segmentEval_wordValue hs, ?_, fun hlt => (hlt.ne (congrArg descentKey he)).elim⟩
    intro _
    rw [fillingWord, he]

/-- The one-row tableau used in the principal specialization is unique and has no descents. -/
theorem singleRow_unique (n : ℕ) :
    ∃! x : SYT (Nat.Partition.indiscrete n), tableauDes x = ∅ ∧
      ∀ y : SYT (Nat.Partition.indiscrete n), y = x := by
  have hd (x : SYT (Nat.Partition.indiscrete n)) : tableauDes x = ∅ := by
    ext
    simp [tableauDes, rowAt_single]
  have he (x : SYT (Nat.Partition.indiscrete n)) : x.val = Equiv.refl _ := by
    let v : CutSequence n n (tableauDes x) := ⟨id, monotone_id, by rw [hd]; simp⟩
    have hm := (semistandard_single x.val).mp ((tableauStandard_iff _ _).mp x.property)
    exact (standardize_recover x v).symm.trans (standardize_of_monotone hm)
  obtain ⟨x⟩ := syt_nonempty (Nat.Partition.indiscrete n)
  have hu (y : SYT (Nat.Partition.indiscrete n)) : y = x :=
    Subtype.ext ((he y).trans (he x).symm)
  exact ⟨x, ⟨hd x, hu⟩, fun y _ => hu y⟩

end LeanSF.QtKostka
