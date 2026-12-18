module

public import Papers.QtKostka.MarkedCancellation
public import Papers.QtKostka.SignedRefined

/-!
# Cancellation on a fixed refined fiber

Return from prescribed descents to exact descents. For a fixed
set of descents, the ordinary attack count determines the degree.
The unique last failure then partitions the unwanted words.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k}

/-- Fix both the attack count and the exact descent set. -/
theorem exact_descent_zero (hm : width μ ≤ 2) (p : Fin n) (i : Fin (k-1))
    (D : Finset (Fin n)) (a : ℕ) (r : Fin k → ℕ) :
    ∑ u ∈ (Finset.univ.filter (fun u => FinalFailure p i u ∧ inversionCount μ u = a)).filter
      (fun u => descents μ u = D), staircaseSign r u = 0 :=
  zero_exact_marks (descents μ) (fun U => prescribed_descent_zero hm p i U a r) D

/-- The signed sum on a single final failure at exactly the two prescribed statistics. -/
theorem finalFailure_zero (hm : width μ ≤ 2) (p : Fin n) (i : Fin (k-1))
    (D : Finset (Fin n)) (d : ℕ) (r : Fin k → ℕ) :
    ∑ u ∈ (refinedWords μ D d k).filter (FinalFailure p i), staircaseSign r u = 0 := by
  apply zero_of_fiber_sums (inversionCount μ)
  intro a
  have he : ((refinedWords μ D d k).filter (FinalFailure p i)).filter
      (fun u => inversionCount μ u = a) =
    ((Finset.univ.filter (fun u => FinalFailure p i u ∧ inversionCount μ u = a)).filter
      (fun u => descents μ u = D)).filter
        (fun _ => a + ∑ j ∈ D, (n - cutoff μ j) = d) := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_refinedWords,fillingDegree]
    constructor
    · rintro ⟨⟨⟨hD,hd⟩,hf⟩,ha⟩
      exact ⟨⟨⟨hf,ha⟩,hD⟩,by rwa [← hD,← ha]⟩
    · rintro ⟨⟨⟨hf,ha⟩,hD⟩,hd⟩
      exact ⟨⟨⟨hD,by rwa [hD,ha]⟩,hf⟩,ha⟩
  rw [he]
  by_cases ht : a + ∑ j ∈ D, (n - cutoff μ j) = d
  · simpa [ht] using exact_descent_zero hm p i D a r
  · simp [ht]

/-- Removing every non-Yamanouchi word leaves the signed sum unchanged. -/
theorem staircaseSign_sum (hm : width μ ≤ 2) (D : Finset (Fin n)) (d : ℕ) (r : Fin k → ℕ) :
    ∑ u ∈ refinedWords μ D d k, staircaseSign r u =
      ∑ u ∈ (refinedWords μ D d k).filter Yamanouchi, staircaseSign r u := by
  rw [← Finset.sum_filter_add_sum_filter_not _ Yamanouchi]
  apply add_eq_left.mpr
  let s := (refinedWords μ D d k).filter fun u => ¬ Yamanouchi u
  have hex : ∀ u ∈ s, ∃ x : Fin n × Fin (k-1), FinalFailure x.1 x.2 u := by
    intro u hu
    obtain ⟨a,b,h⟩ := exists_finalFailure (Finset.mem_filter.mp hu).2
    exact ⟨(a,b),h⟩
  by_cases hs : s.Nonempty
  · obtain ⟨x,hx⟩ := hs
    obtain ⟨z,_⟩ := hex x hx
    let _ : Nonempty (Fin n × Fin (k-1)) := ⟨z⟩
    choose! m hm' using hex
    apply zero_of_fiber_sums m
    rintro ⟨a,b⟩
    have he : s.filter (fun u => m u = (a,b)) = (refinedWords μ D d k).filter (FinalFailure a b) := by
      ext u
      conv_lhs => rw [Finset.mem_filter]
      conv_rhs => rw [Finset.mem_filter]
      constructor
      · rintro ⟨hu,hx⟩
        have hf := hm' u hu
        rw [hx] at hf
        exact ⟨(Finset.mem_filter.mp hu).1,hf⟩
      · rintro ⟨hu,hf⟩
        have hx : u ∈ s := Finset.mem_filter.mpr ⟨hu,hf.bad⟩
        exact ⟨hx,Prod.ext (hm' u hx |>.unique hf).1 (hm' u hx |>.unique hf).2⟩
    rw [he]
    exact finalFailure_zero hm a b D d r
  · change ∑ u ∈ s, staircaseSign r u = 0
    rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.sum_empty]

end LeanSF.QtKostka
