module

public import Papers.QtKostka.StripRecovery

/-!
# Horizontal branching for fixed content

An outer tableau is equivalent to a pair consisting of the shape
left after deleting the largest letter and a tableau of that shape.
The multiplicity of the largest letter can be zero.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {m k : ℕ} {μ : Nat.Partition m} {α : Fin (k+1) → ℕ}

/-- Smaller semistandard tableaux indexed by the permitted inner diagrams. -/
abbrev StripTableaux (m : ℕ) (lam : Nat.Partition n) (α : Fin (k+1) → ℕ) :=
  Σ μ : {μ : Nat.Partition m // HorizontalStrip μ lam}, SSYT μ.val (initialContent α)

/-- Horizontal insertion on semistandard tableaux of the required content. -/
noncomputable def insertTableau (hα : IsWeakComposition n α) :
    StripTableaux m lam α → SSYT lam α := fun x =>
  ⟨⟨stripWord x.1.property x.2.val.val,
    (stripWord_content x.1.property hα).mpr x.2.val.property⟩,
    (stripWord_semistandard x.1.property).mpr x.2.property⟩

/-- Both the inner shape and the word are recovered after insertion. -/
theorem insertTableau_injective (hα : IsWeakComposition n α) :
    Function.Injective (insertTableau (m := m) (lam := lam) hα) := by
  rintro ⟨⟨μ,h⟩,u⟩ ⟨⟨ν,g⟩,v⟩ he
  have hw : stripWord h u.val.val = stripWord g v.val.val :=
    congrArg (fun t : SSYT lam α => t.val.val) he
  obtain rfl := stripWord_shape hw
  have huv : u = v := Subtype.ext (Subtype.ext (stripWord_injective h hw))
  rw [huv]

/-- Deletion gives the inverse on all outer tableaux. -/
theorem insertTableau_surjective (hα : IsWeakComposition n α)
    (hm : m + α (Fin.last k) = n) :
    Function.Surjective (insertTableau (m := m) (lam := lam) hα) := by
  rintro ⟨⟨w,hw⟩,hs⟩
  let μ := (remainingShape hs).toPartition (remainingShape_size hs hw hm)
  have he : remainingCells lam w = (ofPartition μ).cells :=
    congrArg YoungDiagram.cells (ofPartition_toPartition (remainingShape_size hs hw hm)).symm
  have h := remainingCells_strip hs he
  obtain ⟨u,hu⟩ := stripWord_exists h he
  have hc := (stripWord_content (u := u) h hα).mp (by rwa [hu])
  have ht := (stripWord_semistandard (u := u) h).mp (by rwa [hu])
  exact ⟨⟨⟨μ,h⟩,⟨⟨u,hc⟩,ht⟩⟩,Subtype.ext (Subtype.ext hu)⟩

/-- Bijection implementing the horizontal branching rule including empty alphabets
on the smaller side. -/
noncomputable def stripTableauEquiv (lam : Nat.Partition n) (hα : IsWeakComposition n α)
    (hm : m + α (Fin.last k) = n) : StripTableaux m lam α ≃ SSYT lam α :=
  Equiv.ofBijective (insertTableau hα)
    ⟨insertTableau_injective hα,insertTableau_surjective hα hm⟩

end LeanSF.QtKostka
