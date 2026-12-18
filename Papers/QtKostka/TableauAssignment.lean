module

public import Papers.QtKostka.TableauIndex

/-!
# Assignment of descent sets to tableaux

A tableau receives the occurrence with the same index in the sorted
multiset. A different matching gives exactly the same multiset of
assignments in each cocharge.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ}

/-- Assignment along any specified ordering of the tableaux in one degree. -/
noncomputable def assignBy (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n)
    (e : TableauLevel lam d ≃ Fin (orderedDescents μ d lam).length) (x : TableauLevel lam d) :
    Finset (Fin n) := (orderedDescents μ d lam).get (e x)

/-- Reindexing by any equivalence preserves the descent multiset at this cocharge. -/
theorem assignBy_multiset (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n)
    (e : TableauLevel lam d ≃ Fin (orderedDescents μ d lam).length) :
    Finset.univ.val.map (assignBy μ d lam e) = descentInventory μ d lam := by
  change Finset.univ.val.map ((orderedDescents μ d lam).get ∘ e) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Fin.univ_val_map,
    List.ofFn_get, orderedDescents_val]

/-- Definition 1.8, with the specified lexicographic rank of the reading word. -/
noncomputable def tableauD (μ : Nat.Partition n) (x : SYT lam) : Finset (Fin n) :=
  assignBy μ (cocharge x) lam (tableauIndex μ (cocharge x) lam) ⟨x,rfl⟩

/-- Restricting to one cocharge makes the two-list matching explicit. -/
theorem tableauD_level (μ : Nat.Partition n) {d : ℕ} (x : TableauLevel lam d) :
    tableauD μ x.val = assignBy μ d lam (tableauIndex μ d lam) x := by
  obtain ⟨x,rfl⟩ := x
  rfl

/-- The multiset of the actual assignments is exactly the result of the deletions. -/
theorem tableauD_multiset (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    Finset.univ.val.map (fun x : TableauLevel lam d => tableauD μ x.val) =
      descentInventory μ d lam := by
  simp only [tableauD_level]
  exact assignBy_multiset μ d lam _

/-- The assigned tableaux at a fixed pair of statistics. -/
abbrev AssignedTableaux (lam μ : Nat.Partition n) (d : ℕ) (D : Finset (Fin n)) :=
  {x : TableauLevel lam d // tableauD μ x.val = D}

/-- Each occurrence in a given descent fiber is accounted for exactly once. -/
theorem assignedTableaux_card (lam μ : Nat.Partition n) (d : ℕ) (D : Finset (Fin n)) :
    Fintype.card (AssignedTableaux lam μ d D) = (exactOdd lam μ d D).card := by
  rw [← count_oddInventory, ← descentInventory_eq, ← tableauD_multiset, Multiset.count_map,
    ← Finset.filter_val, ← Finset.card_def]
  simpa only [eq_comm (a := D)] using
    (Fintype.card_subtype (fun x : TableauLevel lam d => tableauD μ x.val = D))

/-- Equation (98) using the actual assigned descent sets. -/
theorem tableau_refined (R : Type*) [CommRing R] (lam μ : Nat.Partition n)
    (d : ℕ) (D : Finset (Fin n)) :
    (schurBasis R n).repr (refinedFunction R μ D d) lam =
      (Fintype.card (AssignedTableaux lam μ d D) : R) := by
  rw [refinedFunction_repr_odd, assignedTableaux_card]

end LeanSF.QtKostka
