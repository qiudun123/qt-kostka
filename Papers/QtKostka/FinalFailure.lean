module

public import Papers.QtKostka.SuffixFailure

/-!
# Partition of non-Yamanouchi words by the rightmost failure

The choice uses only the suffix at and after the failing letter,
so it is unchanged by any operation on the strict prefix.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k}

/-- The last failure and its adjacent pair are unique. -/
theorem FinalFailure.unique (h : FinalFailure p i w) {q : Fin n} {j : Fin (k-1)}
    (g : FinalFailure q j w) : p = q ∧ i = j := by
  have hp : p = q := le_antisymm (le_of_not_gt fun a => h.1.not_ge (g.2 p.val a i))
    (le_of_not_gt fun a => g.1.not_ge (h.2 q.val a j))
  subst q
  have hl := congrArg Fin.val (h.high.symm.trans g.high)
  exact ⟨rfl,Fin.ext (Nat.succ.inj hl)⟩

/-- Every bad word has a final failure. -/
theorem exists_finalFailure (h : ¬Yamanouchi w) :
    ∃ p : Fin n, ∃ i : Fin (k-1), FinalFailure p i w := by
  let s := Finset.univ.filter fun p : Fin n =>
    ∃ i : Fin (k-1), suffixCount w p.val (left i) < suffixCount w p.val (right i)
  have hs : s.Nonempty := by
    unfold Yamanouchi at h
    push Not at h
    obtain ⟨p,i,hi⟩ := h
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi⟩⟩
  obtain ⟨i,hi⟩ := (Finset.mem_filter.mp (s.max'_mem hs)).2
  refine ⟨s.max' hs,i,hi,?_⟩
  intro q hq j
  rcases lt_or_ge q n with hn | hn
  · by_contra! hl
    have hh : (⟨q,hn⟩ : Fin n) ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hl⟩
    exact hq.not_ge (s.le_max' _ hh)
  · rw [suffixCount_past w hn,suffixCount_past w hn]

/-- Every word assigned to this pair is outside the suffix condition. -/
theorem FinalFailure.bad (h : FinalFailure p i w) : ¬ Yamanouchi w :=
  fun hy => h.1.not_ge (hy p i)

/-- Prefix changes cannot affect a final failure. -/
theorem FinalFailure.congr (h : FinalFailure p i w) (hv : ∀ j, p ≤ j → v j = w j) :
    FinalFailure p i v := by
  have he (t : ℕ) (ht : p.val ≤ t) (a : Fin k) : suffixCount v t a = suffixCount w t a := by
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j _
    exact and_congr_right fun hj => by rw [hv j (ht.trans hj)]
  refine ⟨?_,fun t ht j => ?_⟩
  · rw [he _ le_rfl,he _ le_rfl]
    exact h.1
  · rw [he _ ht.le,he _ ht.le]
    exact h.2 _ ht j

end LeanSF.QtKostka
