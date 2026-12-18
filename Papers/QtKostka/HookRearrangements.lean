module

public import Papers.QtKostka.HookSorting
import Mathlib.Tactic.FinCases

/-!
# Initial rearrangements in the four columns

Each selected sequence has different digits in its first block.
The two permutations of that block therefore give exactly two terms.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}

/-- Block permutations are unchanged by identifying equal lists of parts. -/
theorem relabel_rearranges (h : List.ofFn α = List.ofFn β) (e f : Fin n → ℕ) :
    Rearranges β e f ↔ Rearranges α e f := by
  obtain rfl := alphabetSize_eq h
  obtain rfl := List.ofFn_injective h
  rfl

/-- The only nontrivial block permutation for this content is the first transposition. -/
theorem blockPerm211 {T : StandardWord 4} (h : BlockPerm content211 T) :
    T = Equiv.refl _ ∨ T = Equiv.swap 0 1 := by
  have ha : T 0 ∈ ({0,1} : Finset (Fin 4)) := by
    rw [← show labelBlock 4 content211 0 = {0,1} by decide]
    exact (h 0 0).mp (by decide)
  have hb : T 1 ∈ ({0,1} : Finset (Fin 4)) := by
    rw [← show labelBlock 4 content211 0 = {0,1} by decide]
    exact (h 0 1).mp (by decide)
  have hc : T 2 = 2 := by
    rw [← Finset.mem_singleton, ← show labelBlock 4 content211 1 = {2} by decide]
    exact (h 1 2).mp (by decide)
  have hd : T 3 = 3 := by
    rw [← Finset.mem_singleton, ← show labelBlock 4 content211 2 = {3} by decide]
    exact (h 2 3).mp (by decide)
  have hn := T.injective.ne (by decide : (0 : Fin 4) ≠ 1)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hn (ha.trans hb.symm)).elim
  · left
    apply Equiv.ext
    intro i
    fin_cases i
    exacts [ha,hb,hc,hd]
  · right
    apply Equiv.ext
    intro i
    fin_cases i
    exacts [ha,hb,hc,hd]
  · exact (hn (ha.trans hb.symm)).elim

/-- The exact two rearrangements of any exponent with these blocks. -/
theorem rearranges211 (e f : Fin 4 → ℕ) :
    Rearranges content211 e f ↔ f = e ∨ f = e ∘ Equiv.swap 0 1 := by
  constructor
  · rintro ⟨T,ht,hf⟩
    rcases blockPerm211 ht with rfl | rfl
    · exact .inl (funext hf)
    · exact .inr (funext hf)
  · rintro (rfl | rfl)
    · exact rearranges_refl _ _
    · exact ⟨_,blockPerm_swap (a := 0) (i := 0) (j := 1) (by decide) (by decide),fun _ => rfl⟩

/-- The two starting pairs, specified in a fixed order only for the computation. -/
def hookStart (j : Fin 4) : List (ColoredTerm 4) :=
  [(hookDigits j, hookInitial j),(hookDigits j ∘ Equiv.swap 0 1,hookInitial j)]

/-- The two terms occur exactly once with the initial color. -/
theorem hookStart_perm (j : Fin 4) :
    (initialTerms (hookExponent j) (hookInitial j)).Perm (hookStart j) := by
  have hn : (hookStart j).Nodup := by fin_cases j <;> decide
  apply (List.perm_ext_iff_of_nodup (initialTerms_nodup _ _) hn).mpr
  rintro ⟨e,z⟩
  rw [mem_initialTerms (rows_total _), relabel_rearranges content211_rows, rearranges211]
  change (e = hookDigits j ∨ e = hookDigits j ∘ Equiv.swap 0 1) ∧ z = hookInitial j ↔ _
  simp [hookStart, or_and_right]

end LeanSF.QtKostka
