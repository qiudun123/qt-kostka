module

public import Papers.QtKostka.OrbitBasis

/-!
# Artin exponents from permutations

The digit indexed by a label counts larger labels strictly to its left.
A first difference of the reading words detects a different digit. This
gives a bijection with the staircase of exponents used in the orbit basis.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {S T : StandardWord n} {i j : Fin n}

/-- The larger labels appearing earlier than i. -/
def largerBefore (T : StandardWord n) (i : Fin n) : Finset (Fin n) :=
  (Finset.Ioi i).filter fun a => T.symm a < T.symm i

/-- Each digit satisfies the Artin bound. -/
theorem largerBefore_lt (T : StandardWord n) (i : Fin n) :
    (largerBefore T i).card < n - i.val := by
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt ?_
  rw [Fin.card_Ioi]
  omega

/-- The inverse-permutation inversion code with the Artin bounds. -/
def artinCode (T : StandardWord n) : ArtinExponent n :=
  fun i => ⟨(largerBefore T i).card, largerBefore_lt T i⟩

/-- The smaller label of a first difference has a strictly smaller digit
in the word where it occurs first. -/
theorem artinCode_lt_of_first {p : Fin n} (hp : ∀ q, q < p → T q = S q)
    (h : T p < S p) : (artinCode T (T p)).val < (artinCode S (T p)).val := by
  have he (a : Fin n) (ha : T.symm a < p) : S.symm a = T.symm a := by
    apply S.injective
    rw [← hp _ ha, S.apply_symm_apply, T.apply_symm_apply]
  have ht : p < S.symm (T p) := by
    rcases lt_trichotomy p (S.symm (T p)) with h₁ | h₁ | h₁
    · exact h₁
    · exact (h.ne ((S.apply_symm_apply (T p)).symm.trans (congrArg S h₁.symm))).elim
    · have e := hp _ h₁
      rw [S.apply_symm_apply] at e
      exact (h₁.ne (T.injective e)).elim
  apply Finset.card_lt_card
  constructor
  · intro a ha
    obtain ⟨hl, hr⟩ := Finset.mem_filter.mp ha
    rw [T.symm_apply_apply] at hr
    exact Finset.mem_filter.mpr ⟨hl, (he a hr).trans_lt (hr.trans ht)⟩
  · intro hs
    have hv : S p ∈ largerBefore S (T p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr h, by rw [S.symm_apply_apply]; exact ht⟩
    have hd := (Finset.mem_filter.mp (hs hv)).2
    rw [T.symm_apply_apply] at hd
    have hx := he _ hd
    rw [S.symm_apply_apply] at hx
    exact hd.ne hx.symm

/-- No two permutations have the same digits. -/
theorem artinCode_injective (n : ℕ) : Function.Injective (artinCode (n := n)) := by
  intro T S he
  by_contra hne
  let s := Finset.univ.filter fun i => T i ≠ S i
  have hs : s.Nonempty := by
    by_contra h
    apply hne
    exact Equiv.ext fun i => by
      by_contra hn
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩
  let p := s.min' hs
  have hp : ∀ q, q < p → T q = S q := by
    intro q hq
    by_contra h
    exact hq.not_ge (Finset.min'_le s q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have h : T p ≠ S p := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  rcases lt_or_gt_of_ne h with hl | hl
  · have hd := artinCode_lt_of_first hp hl
    rw [he] at hd
    exact lt_irrefl _ hd
  · have hd := artinCode_lt_of_first (fun q hq => (hp q hq).symm) hl
    rw [he] at hd
    exact lt_irrefl _ hd

/-- Counting the staircase gives surjectivity without a numeric search. -/
theorem artinCode_bijective (n : ℕ) : Function.Bijective (artinCode (n := n)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨artinCode_injective n, by rw [Fintype.card_perm, Fintype.card_fin, card_artinExponent]⟩

/-- When two labels are reversed in the word, their digits are strictly reversed. -/
theorem artinCode_reverse (hij : i < j) (ht : T.symm j < T.symm i) :
    (artinCode T j).val < (artinCode T i).val := by
  apply Finset.card_lt_card
  constructor
  · intro a ha
    obtain ⟨hl, hr⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr (hij.trans (Finset.mem_Ioi.mp hl)),
      hr.trans ht⟩
  · intro he
    have hj : j ∈ largerBefore T i := Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr hij, ht⟩
    exact lt_irrefl _ (Finset.mem_Ioi.mp (Finset.mem_filter.mp (he hj)).1)

end LeanSF.QtKostka
