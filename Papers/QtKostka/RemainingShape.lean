module

public import Papers.QtKostka.TableauGeometry
public import SymmetricFunctions.Core.Hall

/-!
# Removing the largest entry from a semistandard tableau

In the original reading order the positions left after deletion need
not be consecutive. We keep their actual cell coordinates. They form
a Young diagram, including when the last multiplicity is zero.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {m k : ℕ} {μ : Nat.Partition m} {w : Fin n → Fin (k+1)}

/-- Cell coordinates of a reading position, forgetting the membership proof. -/
noncomputable def boxAt (lam : Nat.Partition n) (i : Fin n) : ℕ × ℕ :=
  (reading lam i).val

/-- Each cell occurs only once. -/
theorem boxAt_injective (lam : Nat.Partition n) : Function.Injective (boxAt lam) :=
  fun _ _ h => (reading lam).injective (Subtype.ext h)

/-- The image of the positions is the original diagram. -/
theorem exists_boxAt {p : ℕ × ℕ} (hp : p ∈ ofPartition lam) :
    ∃ i, boxAt lam i = p :=
  ⟨(reading lam).symm ⟨p,hp⟩,by rw [boxAt, Equiv.apply_symm_apply]⟩

/-- Entries are weakly increasing in the product order. -/
theorem SemistandardWord.mono {u : Fin n → Fin k} (h : SemistandardWord lam u)
    {i j : Fin n} (hle : boxAt lam i ≤ boxAt lam j) : u i ≤ u j := by
  obtain ⟨a,hr,hc⟩ := tableau_position (b := j) (r := rowAt lam i)
    (c := colAt lam j) hle.1 le_rfl
  have h₁ : colAt lam i ≤ colAt lam a := hle.2.trans_eq hc.symm
  have h₂ : rowAt lam a ≤ rowAt lam j := hr.trans_le hle.1
  apply le_trans (b := u a)
  · exact h₁.eq_or_lt.elim (fun e => (congrArg u (index_ext hr.symm e)).le)
      (fun e => h.1 hr.symm e)
  · exact h₂.eq_or_lt.elim (fun e => (congrArg u (index_ext e hc)).le)
      (fun e => (h.2 e hc).le)

/-- Positions carrying letters smaller than the last one, in cell coordinates. -/
noncomputable def remainingCells (lam : Nat.Partition n) (w : Fin n → Fin (k+1)) :
    Finset (ℕ × ℕ) :=
  (Finset.univ.filter fun i => w i ≠ Fin.last k).image (boxAt lam)

/-- Membership in the remaining shape at a specific position. -/
theorem mem_remainingCells (i : Fin n) :
    boxAt lam i ∈ remainingCells lam w ↔ w i ≠ Fin.last k := by
  simp only [remainingCells, Finset.mem_image, (boxAt_injective lam).eq_iff,
    Finset.mem_filter, Finset.mem_univ, true_and, exists_eq_right]

/-- All the retained cells were present in the given shape. -/
theorem remainingCells_subset (lam : Nat.Partition n) (w : Fin n → Fin (k+1)) :
    remainingCells lam w ⊆ (ofPartition lam).cells := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact (reading lam i).property

/-- The remaining shape, as an actual lower set of cells. -/
noncomputable def remainingShape (h : SemistandardWord lam w) : YoungDiagram where
  cells := remainingCells lam w
  isLowerSet := by
    intro p q hle hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨i,rfl⟩ := exists_boxAt ((ofPartition lam).isLowerSet hle (reading lam j).property)
    apply (mem_remainingCells (lam := lam) (w := w) i).mpr
    have hlt := h.mono (i := i) (j := j) hle
    exact fun he => (Finset.mem_filter.mp hj).2 (le_antisymm (Fin.le_last _)
      (he.symm.trans_le hlt))

/-- The retained number of cells is the original size minus the final multiplicity. -/
theorem remainingShape_size (h : SemistandardWord lam w) {α : Fin (k+1) → ℕ}
    (hw : HasContent α w) (hm : m + α (Fin.last k) = n) :
    (remainingShape h).card = m := by
  change (remainingCells lam w).card = m
  rw [remainingCells, Finset.card_image_of_injective _ (boxAt_injective lam)]
  have he := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i => w i = Fin.last k)
  rw [hw, Finset.card_univ, Fintype.card_fin] at he
  exact Nat.add_left_cancel (he.trans ((Nat.add_comm _ _).trans hm).symm)

end LeanSF.QtKostka
