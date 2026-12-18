module

public import Papers.QtKostka.ActivePrefix

/-!
# Two-letter matchings

Both the selected vertical pairs and the selected attacks are
matchings. Removing their endpoints preserves the difference of
the letter counts.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FiniteWordAdjacency FundamentalPolynomials
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k} {V F : Finset (Fin n)} {P : Finset (Fin n × Fin n)}

/-- A set of high-low pairs, using each endpoint only once. -/
def LetterMatching (i : Fin (k-1)) (w : Fin n → Fin k) (V : Finset (Fin n))
    (P : Finset (Fin n × Fin n)) : Prop :=
  (∀ e ∈ P, e.1 ∈ V ∧ e.2 ∈ V ∧ w e.1 = right i ∧ w e.2 = left i) ∧
    Set.InjOn Prod.fst (↑P : Set (Fin n × Fin n)) ∧ Set.InjOn Prod.snd (↑P : Set (Fin n × Fin n))

/-- Positions still free after removing the two ends of every pair. -/
def unpaired (V : Finset (Fin n)) (P : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  V \ (P.image Prod.fst ∪ P.image Prod.snd)

/-- Every unpaired position belongs to the original set. -/
theorem unpaired_subset (V : Finset (Fin n)) (P : Finset (Fin n × Fin n)) :
    unpaired V P ⊆ V := Finset.sdiff_subset

/-- Neither endpoint may be free. -/
theorem paired_not_free {e : Fin n × Fin n} (he : e ∈ P) (V : Finset (Fin n)) :
    e.1 ∉ unpaired V P ∧ e.2 ∉ unpaired V P :=
  ⟨fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
   fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩

/-- The covered positions are a subset of V. -/
theorem LetterMatching.covered (h : LetterMatching i w V P) :
    P.image Prod.fst ∪ P.image Prod.snd ⊆ V := by
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact (h.1 _ he).1
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
    exact (h.1 _ he).2.1

/-- A letter cannot be both low and high. -/
theorem LetterMatching.disjoint (h : LetterMatching i w V P) :
    Disjoint (P.image Prod.fst) (P.image Prod.snd) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨f,hf,heq⟩ := Finset.mem_image.mp hb
  exact (left_lt_right i).ne (((h.1 f hf).2.2.2.symm.trans
    (congrArg w heq)).trans (h.1 e he).2.2.1)

/-- A function summing to zero on the pair has the same total after deletion. -/
theorem LetterMatching.sum_unpaired (h : LetterMatching i w V P) (f : Fin k → ℤ)
    (hf : f (right i) + f (left i) = 0) :
    ∑ a ∈ unpaired V P, f (w a) = ∑ a ∈ V, f (w a) := by
  rw [unpaired, ← Finset.sum_sdiff h.covered (f := fun a => f (w a))]
  rw [Finset.sum_union h.disjoint,Finset.sum_image h.2.1,Finset.sum_image h.2.2,
    ← Finset.sum_add_distrib]
  symm
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro e he
  rw [(h.1 e he).2.2.1,(h.1 e he).2.2.2,hf]

end LeanSF.QtKostka
