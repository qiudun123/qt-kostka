module

public import Papers.QtKostka.TableauLocations

/-!
# Separation across all shapes

Induction on labels identifies every cell of two tableaux with the
same diagonal sequence. The ranges of the two position maps then
recover the shape, after which the reading words agree.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- At the next label, the diagonal sequence and previous boxes determine the location. -/
theorem same_location_of_value (x : SYT lam) (y : SYT μ) {a : Fin n}
    (h : ∀ b < a, tableauLocation x b = tableauLocation y b)
    (he : tableauValue lam x.val a = tableauValue μ y.val a) :
    tableauLocation x a = tableauLocation y a := by
  have hd := contentPower_eq.mp (show contentPower lam (x.val.symm a) =
    contentPower μ (y.val.symm a) from he)
  have hx := contentIndex_add lam (x.val.symm a)
  have hy := contentIndex_add μ (y.val.symm a)
  rw [← tableauLocation_fst x, ← tableauLocation_snd x] at hx
  rw [← tableauLocation_fst y, ← tableauLocation_snd y] at hy
  rcases lt_trichotomy (tableauLocation x a).1 (tableauLocation y a).1 with hr | hr | hr
  · exact (no_earlier_location y x (fun b hb => (h b hb).symm) hr (by omega)).elim
  · exact Prod.ext hr (by omega)
  · exact (no_earlier_location x y h hr (by omega)).elim

/-- Equal sequences identify the locations of all labels. -/
theorem tableauLocation_eq (x : SYT lam) (y : SYT μ)
    (h : ∀ a, tableauValue lam x.val a = tableauValue μ y.val a) :
    tableauLocation x = tableauLocation y := by
  funext a
  generalize he : a.val = d
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    exact same_location_of_value x y (fun b hb =>
      ih b.val (lt_of_lt_of_eq (show b.val < a.val from hb) he) b rfl) (h a)

/-- Equal sequences force equality of the partitions. -/
theorem tableau_shape_eq (x : SYT lam) (y : SYT μ)
    (h : ∀ a, tableauValue lam x.val a = tableauValue μ y.val a) :
    lam = μ := by
  apply (YoungDiagram.equivPartition (n := n)).symm.injective
  apply Subtype.ext
  apply YoungDiagram.ext
  change (YoungDiagram.ofPartition lam).cells = (YoungDiagram.ofPartition μ).cells
  ext p
  rw [mem_location_iff x, mem_location_iff y, tableauLocation_eq x y h]

/-- Within a fixed partition the reading word is recovered as well. -/
theorem tableau_eq_of_values (x y : SYT lam)
    (h : ∀ a, tableauValue lam x.val a = tableauValue lam y.val a) :
    x = y := by
  have he := tableauLocation_eq x y h
  have hi : x.val.symm = y.val.symm := Equiv.ext fun a =>
    (reading lam).injective (Subtype.ext (congrFun he a))
  exact Subtype.ext (congrArg Equiv.symm hi)

/-- All standard tableaux of degree n, with the shape recorded in the index. -/
abbrev ShapedTableau (n : ℕ) := Σ lam : Nat.Partition n, SYT lam

/-- The joint eigenvalue list for all shapes. -/
noncomputable def tableauSpectrum (x : ShapedTableau n) : Fin n → ColorField n :=
  tableauValue x.1 x.2.val

/-- The joint spectrum of the elements used here separates every tableau of degree n. -/
theorem tableauSpectrum_injective (n : ℕ) : Function.Injective (tableauSpectrum (n := n)) := by
  rintro ⟨lam,x⟩ ⟨μ,y⟩ h
  have hv : ∀ a, tableauValue lam x.val a = tableauValue μ y.val a := congrFun h
  obtain rfl := tableau_shape_eq x y hv
  rw [tableau_eq_of_values x y hv]

end LeanSF.QtKostka
