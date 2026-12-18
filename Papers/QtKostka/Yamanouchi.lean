module

public import Papers.QtKostka.EnumerateOutput
public import Papers.QtKostka.PrincipalEvaluation
import Mathlib.Tactic.FinCases

/-!
# Suffix inequalities and the one-row specialization

A final segment starts at a reading position. The empty segment
has equal counts of every two letters. Consecutive letters and
reading positions are both numbered from zero.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}

/-- Number of occurrences of a letter at or after p. -/
def suffixCount (w : Fin n → Fin k) (p : ℕ) (a : Fin k) : ℕ :=
  (Finset.univ.filter fun j : Fin n => p ≤ j.val ∧ w j = a).card

/-- The suffix condition of the supplementary Yamanouchi comparison. -/
def Yamanouchi (w : Fin n → Fin k) : Prop :=
  ∀ (p : Fin n) (i : Fin (k-1)), suffixCount w p.val (right i) ≤ suffixCount w p.val (left i)

/-- Segments starting past the word add no conditions. -/
theorem suffixCount_past (w : Fin n → Fin k) {p : ℕ} (hp : n ≤ p) (a : Fin k) :
    suffixCount w p a = 0 := by
  simp [suffixCount, fun j : Fin n => not_le.mpr (j.isLt.trans_le hp)]

/-- Testing all natural indices gives the same predicate, also for empty words. -/
theorem yamanouchi_iff (w : Fin n → Fin k) :
    Yamanouchi w ↔ ∀ (p : ℕ) (i : Fin (k-1)),
      suffixCount w p (right i) ≤ suffixCount w p (left i) := by
  constructor
  · intro h p i
    rcases lt_or_ge p n with hp | hp
    · exact h ⟨p,hp⟩ i
    · rw [suffixCount_past w hp,suffixCount_past w hp]
  · exact fun h p => h p.val

/-- Invariance under identifying a displayed content with the partition rows. -/
theorem relabelContent_yamanouchi (h : List.ofFn α = List.ofFn β) (w : ContentWords n α) :
    Yamanouchi (relabelContent n h w).val ↔ Yamanouchi w.val := by
  obtain rfl := alphabetSize_eq h
  obtain rfl := List.ofFn_injective h
  rfl

/-- The inversion count is also unchanged. -/
theorem relabelContent_ordinary (h : List.ofFn α = List.ofFn β) (w : ContentWords n α) :
    ordinaryInversions (relabelContent n h w).val = ordinaryInversions w.val := by
  obtain rfl := alphabetSize_eq h
  obtain rfl := List.ofFn_injective h
  rfl

/-- There is no cell above the first row. -/
theorem oneRow_domain (n : ℕ) : descentDomain (Nat.Partition.indiscrete n) = ∅ := by
  ext i
  simp [mem_descentDomain,rowAt_single]

/-- All descent sets are empty. -/
theorem oneRow_descents {A : Type*} [LinearOrder A] (w : Fin n → A) :
    descents (Nat.Partition.indiscrete n) w = ∅ := by
  simp [descents,oneRow_domain]

/-- The two HHL statistics and the degree in a single row. -/
theorem oneRow_statistics {A : Type*} [LinearOrder A] (w : Fin n → A) :
    majorIndex (Nat.Partition.indiscrete n) w = 0 ∧
    inversion (Nat.Partition.indiscrete n) w = ordinaryInversions w ∧
    fillingDegree (Nat.Partition.indiscrete n) w = ordinaryInversions w := by
  have h : inversionCount (Nat.Partition.indiscrete n) w = ordinaryInversions w := by
    rw [inversionCount_eq_sum,ordinaryInversions_sum,Finset.sum_comm (s := Finset.univ)]
    simp only [Finset.card_filter,cutoff,oneRow_domain,Finset.notMem_empty,ite_false,
      Fin.isLt,true_and]
  simp [majorIndex,inversion,fillingDegree,oneRow_descents,h]

end LeanSF.QtKostka
