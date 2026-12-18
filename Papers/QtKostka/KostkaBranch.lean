module

public import Papers.QtKostka.StripBijection

/-!
# Branching of ordinary Kostka numbers

Count the disjoint union over all inner partitions. For a zero-letter
alphabet the unique empty word gives the initial coefficient.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {m k : ℕ} {μ : Nat.Partition m} {α : Fin (k+1) → ℕ}

/-- The empty shape has a unique tableau for every weak composition of zero. -/
theorem kostkaCount_empty (lam : Nat.Partition 0) {β : Fin k → ℕ}
    (hβ : IsWeakComposition 0 β) : kostkaCount lam β = 1 := by
  let u : Fin 0 → Fin k := Fin.elim0
  have hu : HasContent β u := by
    intro a
    have ha : β a ≤ ∑ i, β i :=
      Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    rw [show ∑ i, β i = 0 from hβ] at ha
    simp [Nat.eq_zero_of_le_zero ha]
  have hs : SemistandardWord lam u :=
    ⟨fun {i} => Fin.elim0 i,fun {i} => Fin.elim0 i⟩
  exact Fintype.card_eq_one_iff.mpr ⟨⟨⟨u,hu⟩,hs⟩,
    fun _ => Subtype.ext (Subtype.ext (Subsingleton.elim _ _))⟩

/-- Branching by the largest letter, expressed as a sum over all partitions of
the initial weight, with zero contributions from forbidden shapes. -/
theorem kostkaCount_branch (lam : Nat.Partition n) (hα : IsWeakComposition n α)
    (hm : m + α (Fin.last k) = n) :
    kostkaCount lam α =
      ∑ μ : Nat.Partition m, if HorizontalStrip μ lam then kostkaCount μ (initialContent α)
        else 0 := by
  rw [kostkaCount, ← Fintype.card_congr (stripTableauEquiv lam hα hm), Fintype.card_sigma,
    ← Fintype.sum_subtype_add_sum_subtype (fun μ : Nat.Partition m => HorizontalStrip μ lam)]
  have hy (x : {μ : Nat.Partition m // HorizontalStrip μ lam}) :
      (if HorizontalStrip x.val lam then kostkaCount x.val (initialContent α) else 0) =
        Fintype.card (SSYT x.val (initialContent α)) := ite_eq_left x.property
  have hn (x : {μ : Nat.Partition m // ¬HorizontalStrip μ lam}) :
      (if HorizontalStrip x.val lam then kostkaCount x.val (initialContent α) else 0) = 0 :=
    ite_eq_right x.property
  simp only [hy, hn, Finset.sum_const_zero, add_zero]

/-- The smaller content vector has precisely the remaining weight. -/
theorem initialContent_weak (hα : IsWeakComposition n α)
    (hm : m + α (Fin.last k) = n) : IsWeakComposition m (initialContent α) :=
  Nat.add_right_cancel ((initialContent_total hα).trans hm.symm)

end LeanSF.QtKostka
