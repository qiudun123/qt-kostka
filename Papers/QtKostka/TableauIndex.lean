module

public import Papers.QtKostka.TableauLists
public import Mathlib.Data.Multiset.Sort

/-!
# Ordering the two lists

Keep repetitions of descent sets and use their binary words in increasing
order. On the tableaux use the lexicographic order of their reading words.
The lengths agree by the deletion and cocharge theorems.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ}

/-- The increasing reading-word key for a standard tableau. -/
def tableauKey (x : SYT lam) : Lex (Fin n → Fin n) := toLex (fun i => x.val i)

/-- The word specifies all entries of the tableau. -/
theorem tableauKey_injective (lam : Nat.Partition n) :
    Function.Injective (tableauKey (lam := lam)) :=
  fun _ _ h => Subtype.ext (Equiv.ext fun i => congrFun (toLex.injective h) i)

/-- Binary order of subsets, padded by bottom-row zeros on the actual descent sets. -/
noncomputable abbrev binaryOrder (n : ℕ) : LinearOrder (Finset (Fin n)) :=
  LinearOrder.lift' descentKey (descentKey_injective n)

/-- The sorted multiset with every occurrence retained. -/
noncomputable def orderedDescents (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    List (Finset (Fin n)) := by
  let _ := binaryOrder n
  let _ : LE (Finset (Fin n)) := (binaryOrder n).toLE
  exact (descentInventory μ d lam).sort (· ≤ ·)

/-- Sorting preserves multiplicities. -/
theorem orderedDescents_val (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    (orderedDescents μ d lam : Multiset (Finset (Fin n))) = descentInventory μ d lam := by
  let _ := binaryOrder n
  let _ : LE (Finset (Fin n)) := (binaryOrder n).toLE
  exact Multiset.sort_eq (descentInventory μ d lam) (· ≤ ·)

/-- The binary words occur in increasing order. -/
theorem orderedDescents_sorted (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    (orderedDescents μ d lam).Pairwise (fun D E => descentKey D ≤ descentKey E) := by
  let _ := binaryOrder n
  let _ : LE (Finset (Fin n)) := (binaryOrder n).toLE
  exact Multiset.pairwise_sort (descentInventory μ d lam) (· ≤ ·)

/-- Tableaux to be ordered at the specified cocharge. -/
abbrev TableauLevel (lam : Nat.Partition n) (d : ℕ) := {x : SYT lam // cocharge x = d}

/-- The two lists have the same length. -/
theorem tableauLevel_card (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    Fintype.card (TableauLevel lam d) = (orderedDescents μ d lam).length := by
  rw [← Multiset.coe_card, orderedDescents_val, descentInventory_card, cochargeLevel]
  exact Fintype.card_subtype _

/-- The order used for the list of tableaux at one cocharge. -/
noncomputable abbrev tableauLevelOrder (lam : Nat.Partition n) (d : ℕ) :
    LinearOrder (TableauLevel lam d) :=
  LinearOrder.lift' (fun x => tableauKey x.val) ((tableauKey_injective lam).comp Subtype.val_injective)

/-- Map a tableau to its index in the increasing list. -/
noncomputable def tableauIndex (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    TableauLevel lam d ≃ Fin (orderedDescents μ d lam).length :=
  (@Fintype.orderIsoFinOfCardEq (TableauLevel lam d) (tableauLevelOrder lam d) _
    _ (tableauLevel_card μ d lam)).toEquiv.symm

/-- Position comparison agrees with the reading-word comparison. -/
theorem tableauIndex_lt (μ : Nat.Partition n) {d : ℕ} (x y : TableauLevel lam d) :
    tableauIndex μ d lam x < tableauIndex μ d lam y ↔ tableauKey x.val < tableauKey y.val := by
  let _ := tableauLevelOrder lam d
  let e := Fintype.orderIsoFinOfCardEq (TableauLevel lam d) (tableauLevel_card μ d lam)
  exact e.symm.lt_iff_lt

end LeanSF.QtKostka
