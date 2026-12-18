module

public import Papers.QtKostka.RefinementCount

/-!
# Certificates for complete content tables

Entries store a word, the positions of its letters in decreasing
standard order and a proposed refinement. Completeness concerns
only the words. The other two fields are verified as needed.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {l : ℕ} {β : Fin l → ℕ}

/-- Word, decreasing position list and refining permutation. -/
abbrev TableEntry (n k : ℕ) := (Fin n → Fin k) × (Fin n → Fin n) × (Fin n → Fin n)

/-- The table contains each word of the given content exactly once. -/
def FullTable (α : Fin k → ℕ) (S : List (TableEntry n k)) : Prop :=
  IsWeakComposition n α ∧ (∀ t ∈ S, HasContent α t.1) ∧ (S.map Prod.fst).Nodup ∧
    S.length = n.factorial / ∏ a, (α a).factorial

/-- Extract a table entry for an arbitrary word. -/
theorem FullTable.contains {S : List (TableEntry n k)} (hs : FullTable α S)
    (w : ContentWords n α) : ∃ t ∈ S, t.1 = w.val := by
  apply List.mem_map.mp
  apply contentList_complete hs.1 _ _ hs.2.2.1 _ w
  · intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact hs.2.1 u hu
  · rw [List.length_map,hs.2.2.2]

/-- Verify a list one proposition at a time. -/
theorem everyEntry {A : Type*} {S : List A} {P : A → Prop} [DecidablePred P]
    (h : S.all (fun t => decide (P t)) = true) : ∀ t ∈ S, P t :=
  fun t ht => of_decide_eq_true (List.all_eq_true.mp h t ht)

/-- The position projection in a table is certified independently of the statistics. -/
def PositionTable (S : List (TableEntry n k)) : Prop :=
  ∀ t ∈ S, ∀ i j, i < j →
    t.1 (t.2.1 j) < t.1 (t.2.1 i) ∨ t.1 (t.2.1 j) = t.1 (t.2.1 i) ∧ t.2.1 j < t.2.1 i

/-- A position list carried by a verified entry is the actual list. -/
theorem PositionTable.correct {S : List (TableEntry n k)} (hs : PositionTable S)
    {t : TableEntry n k} (ht : t ∈ S) :
    positionKey (standardize t.1) = toLex t.2.1 :=
  certifyPositionKey _ _ (hs t ht)

/-- Rewriting the content of a packet preserves both its degree and its invariance. -/
theorem packet_cast (h : List.ofFn α = List.ofFn β) (s : ℕ) (L : List (OrbitTerm n)) :
    Packet α s L ↔ Packet β s L := by
  obtain rfl := alphabetSize_eq h
  obtain rfl := List.ofFn_injective h
  rfl

/-- Changing the displayed alphabet in the higher zero test. -/
theorem higherZeros_cast (h : List.ofFn α = List.ofFn β) (μ : Nat.Partition n)
    (D : Finset (Fin n)) (B : Fin n → ℕ) (L : List (OrbitTerm n)) :
    HigherZeros μ D α B L ↔ HigherZeros μ D β B L := by
  obtain rfl := alphabetSize_eq h
  obtain rfl := List.ofFn_injective h
  rfl

end LeanSF.QtKostka
