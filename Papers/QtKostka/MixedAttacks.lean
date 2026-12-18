module

public import Papers.QtKostka.MiddlePositions

/-!
# The two kinds of mixed attacking inversions

Separate the attack from a covered position to a free position
and its reverse configuration. Each kind is counted by middle
positions with a specified letter.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k} {P : Finset (Fin n × Fin n)} {V F : Finset (Fin n)}

/-- Attacks from the paired positions to the free positions. -/
noncomputable def entering (μ : Nat.Partition n) (w : Fin n → Fin k) (V F : Finset (Fin n)) :=
  (inversionPairs μ w).filter fun e => (e.1 ∈ V ∧ e.1 ∉ F) ∧ e.2 ∈ F

/-- Attacks from the free positions to the paired positions. -/
noncomputable def leaving (μ : Nat.Partition n) (w : Fin n → Fin k) (V F : Finset (Fin n)) :=
  (inversionPairs μ w).filter fun e => e.1 ∈ F ∧ e.2 ∈ V ∧ e.2 ∉ F

/-- Entering inversions correspond exactly to the free low middle letters. -/
theorem entering_card (hm : width μ ≤ 2) (h : LetterMatching i w (activePrefix p i w) P)
    (hF : F = unpaired (activePrefix p i w) P) :
    (entering μ w (activePrefix p i w) F).card =
      (F.filter fun j => IsMiddle μ P j ∧ w j = left i).card := by
  subst F
  apply Finset.card_bij (fun e _ => e.2)
  · intro e he
    obtain ⟨hv,⟨ha,hn⟩,hb⟩ := Finset.mem_filter.mp he
    obtain ⟨ht,hg⟩ := mem_inversionPairs.mp hv
    obtain ⟨h₁,h₂⟩ := active_inversion ha (unpaired_subset _ _ hb) hg
    obtain ⟨f,hf,hfe⟩ := h.top ha hn h₁
    exact Finset.mem_filter.mpr ⟨hb,⟨f,hf,hfe.symm ▸ ht⟩,h₂⟩
  · intro e he f hf heq
    have ht := (mem_inversionPairs.mp (Finset.mem_filter.mp he).1).1
    have hu := (mem_inversionPairs.mp (Finset.mem_filter.mp hf).1).1
    change e.2 = f.2 at heq
    rw [heq] at ht
    exact Prod.ext (attack_source_unique hm ht hu) heq
  · intro j hj
    obtain ⟨hj,⟨e,he,ht⟩,hl⟩ := Finset.mem_filter.mp hj
    refine ⟨(e.1,j),Finset.mem_filter.mpr ⟨mem_inversionPairs.mpr ⟨ht,?_⟩,
      ⟨(h.1 e he).1,(paired_not_free he _).1⟩,hj⟩,rfl⟩
    exact hl.trans_lt ((left_lt_right i).trans_eq (h.1 e he).2.2.1.symm)

/-- Leaving inversions correspond exactly to the free high middle letters. -/
theorem leaving_card (hm : width μ ≤ 2) (hp : VerticalPairs μ P)
    (h : LetterMatching i w (activePrefix p i w) P)
    (hF : F = unpaired (activePrefix p i w) P) :
    (leaving μ w (activePrefix p i w) F).card =
      (F.filter fun j => IsMiddle μ P j ∧ w j = right i).card := by
  subst F
  apply Finset.card_bij (fun e _ => e.1)
  · intro e he
    obtain ⟨hv,ha,hb,hn⟩ := Finset.mem_filter.mp he
    obtain ⟨ht,hg⟩ := mem_inversionPairs.mp hv
    obtain ⟨h₁,h₂⟩ := active_inversion (unpaired_subset _ _ ha) hb hg
    obtain ⟨f,hf,hfe⟩ := h.bottom hb hn h₂
    exact Finset.mem_filter.mpr ⟨ha,(middle_iff hp).mpr ⟨f,hf,hfe.symm ▸ ht⟩,h₁⟩
  · intro e he f hf heq
    have ht := (mem_inversionPairs.mp (Finset.mem_filter.mp he).1).1
    have hu := (mem_inversionPairs.mp (Finset.mem_filter.mp hf).1).1
    change e.1 = f.1 at heq
    rw [heq] at ht
    exact Prod.ext heq (attack_target_unique hm ht hu)
  · intro j hj
    obtain ⟨hj,hj',hr⟩ := Finset.mem_filter.mp hj
    obtain ⟨e,he,ht⟩ := (middle_iff hp).mp hj'
    refine ⟨(j,e.2),Finset.mem_filter.mpr ⟨mem_inversionPairs.mpr ⟨ht,?_⟩,
      hj,(h.1 e he).2.1,(paired_not_free he _).2⟩,rfl⟩
    exact (h.1 e he).2.2.2.trans_lt ((left_lt_right i).trans_eq hr.symm)

end LeanSF.QtKostka
