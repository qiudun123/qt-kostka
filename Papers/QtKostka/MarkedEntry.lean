module

public import Papers.QtKostka.CertificateEdges

/-!
# Individual ambiguous words in the suffix test

Transfer every component of a finite certificate to the actual
alphabet and invoke the general oddness theorem. Both the original
content and the conjugate content are checked.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {l : ℕ} {β : Fin l → ℕ} {E : Finset (Fin n)} {f : Fin n → Fin n} {c : Fin n → ℕ}

/-- An actual odd word of the displayed content, including a proof of content. -/
def MarkedEntry (μ : Nat.Partition n) (ha : List.ofFn α = List.ofFn (partitionRow lam))
    (y : Fin n → Fin k) : Prop :=
  ∃ h : HasContent α y, OddFilling μ (lam := lam) (relabelContent n ha ⟨y,h⟩)

/-- Check a witness for a particular word possibly sharing its statistics with other words. -/
theorem marked_of_table {S : List (TableEntry n k)} {U : List (TableEntry n l)}
    {s : ℕ} {B : Fin n → ℕ} {L : List (OrbitTerm n)}
    {r : List (Fin (n-1))} {A : List (ExchangeRow n)}
    (he : EdgeTable μ E f c) (hB : ∀ j, boxLabel (reading μ j) = B j)
    (ha : List.ofFn α = List.ofFn (partitionRow lam))
    (hb : List.ofFn β = List.ofFn (partitionRow lam.conjugate))
    (hs : FullTable α S) (hp : PositionTable S) (hu : FullTable β U)
    (hr : sortingSteps lam = r)
    (y : Fin n → Fin k) (p : Fin n → Fin n)
    (hy : HasContent α y)
    (hv : ∀ i j, i < j → y (p j) < y (p i) ∨ y (p j) = y (p i) ∧ p j < p i)
    (ht : ∀ t ∈ S, (tableStats E f c t.1).1 = (tableStats E f c y).1 →
      (∃ i, (∀ j, j < i → t.2.1 j = p j) ∧ t.2.1 i < p i) →
        (tableStats E f c t.1).2 < (tableStats E f c y).2)
    (hd : (s : ℤ) = (n.choose 2 : ℤ) - (tableStats E f c y).2)
    (hg : Packet β s L)
    (hz : ∀ t ∈ U, (∃ i, (∀ j, j < i → (j ∈ (tableStats E f c y).1 ↔ j ∈ tableWeak E f t.1)) ∧
        i ∉ (tableStats E f c y).1 ∧ i ∈ tableWeak E f t.1) → ZeroRefinement β B L t.1 t.2.2)
    (hn : (A.map Prod.fst).Nodup)
    (hm : ∀ g ∈ A.map Prod.fst, (∀ i j, g i = g j → i = j) ∧ ∀ i, g i ∈ labelBlock n α (y i))
    (hc : A.length * (n.factorial / ∏ i, (α i).factorial) = n.factorial)
    (hx : ChecksRows B L r A) (hw : rowTotal A = 1) : MarkedEntry μ ha y := by
  let v : ContentWords n α := ⟨y,hy⟩
  refine ⟨hy,odd_of_certificate (earlierLower_of_table he hs hp ha v p hv ht) ?_ hB
    ((packet_cast hb s L).mp hg) ?_ hr ?_ hx hw⟩
  · rw [(he.output ha v).2]
    exact hd
  · rw [(he.output ha v).1,← higherZeros_cast hb]
    exact higherZeros_of_table he hu hz
  · rw [relabel_lists]
    apply lists_of_refinement_count hs.1 v _ hn hm
    rw [List.length_map]
    exact hc

end LeanSF.QtKostka
