module

public import Papers.QtKostka.FlipLetters

/-!
# The change of shifted content

Ignore the two successive matched sets in computing the difference.
The unmatched flip changes each prefix multiplicity exactly as a full
transposition would. The suffix excess gives the shifted transposition.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k} {P B : Finset (Fin n × Fin n)}

/-- The full set of prefix positions. -/
def strictPrefix (p : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j < p

/-- On total letter counts, the free flip acts like the full prefix flip. -/
theorem matching_flip_sum (h : LetterMatching i w (activePrefix p i w) P)
    (g : LetterMatching i w (unpaired (activePrefix p i w) P) B)
    (f : Fin k → ℤ) :
    ∑ a, f (flipLetters i (unpaired (unpaired (activePrefix p i w) P) B) w a) =
      ∑ a, f (flipLetters i (strictPrefix p) w a) := by
  let δ (x : Fin k) := f (Equiv.swap (left i) (right i) x) - f x
  have hd : δ (right i) + δ (left i) = 0 := by
    simp only [δ,Equiv.swap_apply_left,Equiv.swap_apply_right]
    omega
  suffices (∑ a, f (flipLetters i (unpaired (unpaired (activePrefix p i w) P) B) w a)) -
      ∑ a, f (w a) = (∑ a, f (flipLetters i (strictPrefix p) w a)) - ∑ a, f (w a) from
    by omega
  rw [flipLetters_sum,flipLetters_sum,g.sum_unpaired δ hd,h.sum_unpaired δ hd]
  apply Finset.sum_subset
  · exact fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(mem_activePrefix.mp hj).1⟩
  intro j hj hn
  obtain ⟨hl,hr⟩ := inactive_ne hn (Finset.mem_filter.mp hj).2
  simp [δ,Equiv.swap_apply_of_ne_of_ne hl hr]

/-- A multiplicity is a sum of integer indicators. -/
theorem suffixCount_int (w : Fin n → Fin k) (a : Fin k) :
    (suffixCount w 0 a : ℤ) = ∑ j, if w j = a then (1 : ℤ) else 0 := by
  simp [suffixCount]

/-- The suffix left unchanged by the prefix flip must be accounted for once. -/
theorem strictPrefix_count (w : Fin n → Fin k) (p : Fin n) (i : Fin (k-1)) (a : Fin k) :
    let b := Equiv.swap (left i) (right i) a
    suffixCount (flipLetters i (strictPrefix p) w) 0 a + suffixCount w p.val b =
      suffixCount w 0 b + suffixCount w p.val a := by
  dsimp only
  simp only [suffixCount,Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_or_ge j p with hj | hj
  · have he : Equiv.swap (left i) (right i) (w j) = a ↔
        w j = Equiv.swap (left i) (right i) a := by
      exact (Equiv.swap (left i) (right i)).eq_symm_apply.symm
    simp [flipLetters,strictPrefix,hj,show ¬ p.val ≤ j.val from hj.not_ge,he]
  · simp [flipLetters,strictPrefix,hj.not_gt,show p.val ≤ j.val from hj,add_comm]

/-- The shifted multiplicity vector is transposed, with no extra term. -/
theorem matching_flip_shifted (hf : FinalFailure p i w)
    (h : LetterMatching i w (activePrefix p i w) P)
    (g : LetterMatching i w (unpaired (activePrefix p i w) P) B) :
    shiftedCounts (flipLetters i (unpaired (unpaired (activePrefix p i w) P) B) w) =
      shiftedCounts w ∘ Equiv.swap (left i) (right i) := by
  funext a
  have he := matching_flip_sum h g (fun x => if x = a then (1 : ℤ) else 0)
  rw [← suffixCount_int,← suffixCount_int] at he
  have hc := strictPrefix_count w p i a
  have hb := hf.balance.1
  have hr : (left i).rev.val = (right i).rev.val + 1 := by
    simp only [left,right,Fin.rev]
    omega
  simp only [shiftedCounts,Function.comp_apply]
  dsimp only at hc
  by_cases hl : a = left i
  · subst a
    rw [Equiv.swap_apply_left] at hc ⊢
    omega
  by_cases hh : a = right i
  · subst a
    rw [Equiv.swap_apply_right] at hc ⊢
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hl hh] at hc ⊢
  omega

end LeanSF.QtKostka
