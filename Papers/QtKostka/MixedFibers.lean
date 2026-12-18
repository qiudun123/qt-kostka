module

public import Papers.QtKostka.MarkedEntry
public import Papers.QtKostka.NarrowFormula

/-!
# Resolving the ambiguous fibers

For some fibers a list of their statistics is enough to certify that
every word in the fiber is Yamanouchi. For a mixed fiber we certify
each Yamanouchi word individually. The exact cardinality identity
forces equality of the two subsets in either case.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {E : Finset (Fin n)} {f : Fin n → Fin n} {c : Fin n → ℕ}

/-- Equality of the sets needs a check only for words in mixed fibers. -/
theorem suffix_eq_of_mixed (hm : width μ ≤ 2)
    (h : ∀ v u : OutputWord lam, Yamanouchi v.val → ¬Yamanouchi u.val →
      descents μ v.val = descents μ u.val → fillingDegree μ v.val = fillingDegree μ u.val →
        OddFilling μ v) :
    oddWords lam μ = suffixWords lam := by
  have he (D : Finset (Fin n)) (d : ℕ) :
      ((oddLevel lam μ d).filter fun w => descents μ w.val = D) =
        ((suffixWords lam).filter fun w => descents μ w.val = D ∧ fillingDegree μ w.val = d) := by
    have hc := (oddLevel_filter_card lam μ d D).trans (narrow_fiber_count lam hm D d)
    by_cases hx : ∃ u : OutputWord lam, ¬Yamanouchi u.val ∧
        descents μ u.val = D ∧ fillingDegree μ u.val = d
    · obtain ⟨u,hu,he,hd⟩ := hx
      symm
      apply Finset.eq_of_subset_of_card_le _ hc.le
      intro v hv
      obtain ⟨hy,ha,hb⟩ := Finset.mem_filter.mp hv
      have hv' := h v u (Finset.mem_filter.mp hy).2 hu (ha.trans he.symm) (hb.trans hd.symm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩,hb⟩,ha⟩
    · apply Finset.eq_of_subset_of_card_le _ hc.ge
      intro v hv
      obtain ⟨ho,ha⟩ := Finset.mem_filter.mp hv
      have hb := (Finset.mem_filter.mp ho).2
      have hy : Yamanouchi v.val := by
        by_contra hn
        exact hx ⟨v,hn,ha,hb⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩,ha,hb⟩
  ext v
  have hv := Finset.ext_iff.mp (he (descents μ v.val) (fillingDegree μ v.val)) v
  simpa only [oddLevel,Finset.mem_filter,and_true] using hv

/-- A word passes the suffix test precisely when explicitly marked or in a listed pure fiber. -/
theorem suffix_eq_of_table {S : List (TableEntry n k)}
    (hm : width μ ≤ 2) (he : EdgeTable μ E f c)
    (ha : List.ofFn α = List.ofFn (partitionRow lam))
    (hs : FullTable α S) (M : List (Fin n → Fin k)) (G : List (Finset (Fin n) × ℕ))
    (hx : ∀ t ∈ S, Yamanouchi t.1 ↔ t.1 ∈ M ∨ tableStats E f c t.1 ∈ G)
    (ho : ∀ y ∈ M, MarkedEntry μ ha y) :
    oddWords lam μ = suffixWords lam := by
  apply suffix_eq_of_mixed hm
  intro v u
  obtain ⟨v,rfl⟩ := (relabelContent n ha).surjective v
  obtain ⟨u,rfl⟩ := (relabelContent n ha).surjective u
  rw [relabelContent_yamanouchi,relabelContent_yamanouchi,(he.output ha v).1,(he.output ha u).1,
    (he.output ha v).2,(he.output ha u).2]
  intro hv hu hd hr
  have ht (w : ContentWords n α) : Yamanouchi w.val ↔ w.val ∈ M ∨ tableStats E f c w.val ∈ G := by
    obtain ⟨t,h,he⟩ := hs.contains w
    rw [← he]
    exact hx t h
  rcases (ht v).mp hv with hy | hy
  · obtain ⟨_,hv'⟩ := ho v.val hy
    exact hv'
  · rw [Prod.ext hd hr] at hy
    exact (hu ((ht u).mpr (.inr hy))).elim

end LeanSF.QtKostka
