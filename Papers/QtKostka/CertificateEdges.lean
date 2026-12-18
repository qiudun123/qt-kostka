module

public import Papers.QtKostka.CertificateTable

/-!
# Checking exact statistics in a table

Use the actual downward edges and cutoff at each position.
Both types of descent are needed. The degree includes the entire
tail after each strict descent.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {E : Finset (Fin n)} {f : Fin n → Fin n} {c : Fin n → ℕ}

/-- Downward edges, lower neighbors and cutoffs in reading order. -/
def EdgeTable (μ : Nat.Partition n) (E : Finset (Fin n)) (f : Fin n → Fin n)
    (c : Fin n → ℕ) : Prop :=
  descentDomain μ = E ∧ lower μ = f ∧ cutoff μ = c

/-- Descent set and degree computed with the listed edges. -/
def tableStats (E : Finset (Fin n)) (f : Fin n → Fin n) (c : Fin n → ℕ)
    (w : Fin n → Fin k) : Finset (Fin n) × ℕ :=
  let D := E.filter fun i => w (f i) < w i
  let I := ∑ i : Fin n, (Finset.univ.filter fun j : Fin n =>
    i < j ∧ j.val < c i ∧ w j < w i).card
  (D,I + ∑ i ∈ D, (n - c i))

/-- Compute the weak descent set used to test the higher flags. -/
def tableWeak (E : Finset (Fin n)) (f : Fin n → Fin n)
    (w : Fin n → Fin k) : Finset (Fin n) := E.filter fun i => w (f i) ≤ w i

/-- Equality to both original statistics. -/
theorem EdgeTable.stats (h : EdgeTable μ E f c) (w : Fin n → Fin k) :
    (descents μ w,fillingDegree μ w) = tableStats E f c w := by
  simp only [fillingDegree,inversionCount_eq_sum,descents,h.1,h.2.1,h.2.2,tableStats]

/-- The second descent test is accurate on every entry as well. -/
theorem EdgeTable.weak (h : EdgeTable μ E f c) (w : Fin n → Fin k) :
    weakDescents μ w = tableWeak E f w := by
  rw [weakDescents,h.1,h.2.1,tableWeak]

/-- Pass from a first difference in the finite test to every higher word. -/
theorem higherZeros_of_table {S : List (TableEntry n k)} {B : Fin n → ℕ}
    {D : Finset (Fin n)} {L : List (OrbitTerm n)}
    (h : EdgeTable μ E f c) (hs : FullTable α S)
    (hz : ∀ t ∈ S, (∃ i, (∀ j, j < i → (j ∈ D ↔ j ∈ tableWeak E f t.1)) ∧
        i ∉ D ∧ i ∈ tableWeak E f t.1) → ZeroRefinement α B L t.1 t.2.2) :
    HigherZeros μ D α B L := by
  intro u hu
  obtain ⟨t,ht,he⟩ := hs.contains u
  rw [h.weak,← he,descentKey_lt_iff] at hu
  rw [← he]
  exact ⟨_,hz t ht hu⟩

/-- The same two statistics on a relabeled output word. -/
theorem EdgeTable.output (h : EdgeTable μ E f c)
    (ha : List.ofFn α = List.ofFn (partitionRow lam)) (v : ContentWords n α) :
    descents μ (relabelContent n ha v).val = (tableStats E f c v.val).1 ∧
    fillingDegree μ (relabelContent n ha v).val = (tableStats E f c v.val).2 := by
  have he : (descents μ (relabelContent n ha v).val, fillingDegree μ (relabelContent n ha v).val) =
      tableStats E f c v.val :=
    (congrArg (fun t => (t.1,t.2.2.1)) (relabelContent_statistics μ ha v)).trans (h.stats _)
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- The earlier-position test on the actual output type, with a displayed alphabet. -/
theorem earlierLower_of_table {S : List (TableEntry n k)}
    (h : EdgeTable μ E f c) (hs : FullTable α S) (hp : PositionTable S)
    (ha : List.ofFn α = List.ofFn (partitionRow lam)) (y : ContentWords n α)
    (p : Fin n → Fin n)
    (hy : ∀ i j, i < j → y.val (p j) < y.val (p i) ∨
      y.val (p j) = y.val (p i) ∧ p j < p i)
    (ht : ∀ t ∈ S, (tableStats E f c t.1).1 = (tableStats E f c y.val).1 →
      (∃ i, (∀ j, j < i → t.2.1 j = p j) ∧ t.2.1 i < p i) →
        (tableStats E f c t.1).2 < (tableStats E f c y.val).2) :
    EarlierLower μ (lam := lam) (relabelContent n ha y) := by
  intro v
  obtain ⟨u,rfl⟩ := (relabelContent n ha).surjective v
  have hk {l : ℕ} {β : Fin l → ℕ} (a : List.ofFn α = List.ofFn β) (v : ContentWords n α) :
      standardize (relabelContent n a v).val = standardize v.val := by
    obtain rfl := alphabetSize_eq a
    obtain rfl := List.ofFn_injective a
    rfl
  obtain ⟨t,ht',he'⟩ := hs.contains u
  rw [(h.output ha u).1,(h.output ha y).1,(h.output ha u).2,
    (h.output ha y).2,hk,hk,← he',hp.correct ht',certifyPositionKey _ _ hy]
  exact ht t ht'

end LeanSF.QtKostka
