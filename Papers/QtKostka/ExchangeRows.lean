module

public import Papers.QtKostka.ExchangeNodes

/-!
# Summing the certificates over every refinement

The permutations in the certificate are checked in both directions.
The sum is over all refinements, without discarding any repetitions
of actual values.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {w : ContentWords n α}

/-- A reading word, its inverse and the proposed values at all nodes. -/
abbrev ExchangeRow (n : ℕ) := (Fin n → Fin n) × (Fin n → Fin n) × List ℕ

/-- The actual permutation stored in a validated row. -/
noncomputable def rowPerm (a : ExchangeRow n) (h : ∀ j, a.1 (a.2.1 j) = j) : StandardWord n :=
  Equiv.ofBijective a.1 ((Fintype.bijective_iff_surjective_and_card a.1).mpr
    ⟨fun j => ⟨a.2.1 j,h j⟩,rfl⟩)

/-- The inverse is the listed inverse. -/
theorem rowPerm_inv (a : ExchangeRow n) (h : ∀ j, a.1 (a.2.1 j) = j) :
    ⇑(rowPerm a h).symm = a.2.1 := by
  funext j
  apply (rowPerm a h).injective
  rw [Equiv.apply_symm_apply]
  exact (h j).symm

/-- Word, inverse and exchange values are checked for every listed refinement. -/
def ChecksRows (B : Fin n → ℕ) (L : List (OrbitTerm n)) (r : List (Fin (n-1)))
    (A : List (ExchangeRow n)) : Prop :=
  ∀ a ∈ A, (∀ j, a.1 (a.2.1 j) = j) ∧ checkNodes B L a.2.2 r a.2.1 1 = true

/-- The exclusive or of the output values. -/
def rowTotal (A : List (ExchangeRow n)) : ℕ :=
  xorList (A.map fun a => nodeMask a.2.2 1)

/-- Evaluate the sum over exactly the required set of refinements. -/
theorem rowTotal_sound {B : Fin n → ℕ} (hB : ∀ j, boxLabel (reading μ j) = B j)
    {L : List (OrbitTerm n)} {r : List (Fin (n-1))} {A : List (ExchangeRow n)}
    (hl : ListsRefinements w (A.map Prod.fst)) (ha : ChecksRows B L r A) :
    bitValue n (rowTotal A) =
      ∑ T ∈ allRefinements w, oppositeProduct (fillingOperator μ true) r (orbitList μ L) T := by
  let f (a : ExchangeRow n) := bitValue n (nodeMask a.2.2 1)
  have hn : A.Nodup := hl.1.of_map _
  have hu : Set.InjOn Prod.fst {a | a ∈ A} := (List.nodup_map_iff_inj_on hn).mp hl.1
  rw [rowTotal,bitValue_xorList,List.map_map]
  change (A.map f).sum = _
  rw [← ((List.toFinset_toList hn).map f).sum_eq,Finset.sum_map_toList]
  apply Finset.sum_bij (fun a h => rowPerm a (ha a (List.mem_toFinset.mp h)).1)
  · intro a h
    have hm := (hl.2 a.1).mp (List.mem_map.mpr ⟨a,List.mem_toFinset.mp h,rfl⟩)
    exact mem_allRefinements.mpr (refinement_iff_mem.mpr hm.2)
  · intro a h b g he
    exact hu (List.mem_toFinset.mp h) (List.mem_toFinset.mp g)
      (congrArg (fun T : StandardWord n => ⇑T) he)
  · intro T ht
    have hm := (hl.2 T).mpr ⟨T.injective,refinement_iff_mem.mp (mem_allRefinements.mp ht)⟩
    obtain ⟨a,h,he⟩ := List.mem_map.mp hm
    exact ⟨a,List.mem_toFinset.mpr h,Equiv.ext (congrFun he)⟩
  · intro a h
    symm
    apply checkNodes_sound hB L a.2.2 r _ 1
    rw [rowPerm_inv]
    exact (ha a (List.mem_toFinset.mp h)).2

end LeanSF.QtKostka
