module

public import Papers.QtKostka.TableauIsomorphism

/-!
# Triangularity of the ordinary Kostka numbers

The complete basis vector has the single prescribed support. The
proved comparison of its dominance flag and leading coordinate with
the Schur basis applies to the actual tableau coefficients in (57).
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n}

/-- Reading the tableau count from a single complete basis vector. -/
theorem kostkaCount_coordinate (lam μ : Nat.Partition n) :
    (schurBasis ℚ n).repr (completeBasis ℚ n μ) lam =
      (kostkaCount lam (partitionRow μ) : ℚ) := by
  rw [← hallForm_schur_eq_schurCoeff, completeBasis_eq_product, completeProduct_eq_prod_rows]
  exact hallForm_kostkaCount ℚ lam (rows_total μ)

/-- Support of a complete basis vector in its own coordinates. -/
theorem completeBasis_supported (μ ν : Nat.Partition n)
    (h : (completeBasis ℚ n).repr (completeBasis ℚ n μ) ν ≠ 0) :
    partitionDominanceLE μ ν := by
  rw [Module.Basis.repr_self, Finsupp.single_apply] at h
  by_cases he : μ = ν
  · exact he ▸ partitionDominanceLE_refl μ
  exact (h (ite_eq_right he)).elim

/-- The first part of (66), including the empty diagram. -/
theorem kostkaCount_self (lam : Nat.Partition n) :
    kostkaCount lam (partitionRow lam) = 1 := by
  have he := complete_schur_leading_eq ℚ n lam (completeBasis ℚ n lam)
    (completeBasis_supported lam)
  rw [kostkaCount_coordinate, Module.Basis.repr_self, Finsupp.single_eq_same] at he
  exact_mod_cast he.symm

/-- The second part of (66). The prefix inequality holds also at zero and
beyond either length with the original zero padding. -/
theorem kostkaCount_dominance (h : kostkaCount lam (partitionRow μ) ≠ 0) :
    ∀ k, partitionRowPrefix μ k ≤ partitionRowPrefix lam k := by
  apply schur_support_of_complete_support ℚ n μ (completeBasis ℚ n μ)
    (completeBasis_supported μ) lam
  rw [kostkaCount_coordinate]
  exact_mod_cast h

/-- A canonical row-content tableau exists uniquely for every partition. -/
theorem rowTableau_unique (lam : Nat.Partition n) :
    ∃ x : SSYT lam (partitionRow lam), ∀ y, y = x :=
  Fintype.card_eq_one_iff.mp (kostkaCount_self lam)

/-- Each matrix block has an actual index, including the empty tableau. -/
theorem syt_nonempty (lam : Nat.Partition n) : Nonempty (SYT lam) := by
  obtain ⟨x,_⟩ := rowTableau_unique lam
  exact ⟨⟨standardize x.val.val, (standardize_tableau_iff lam _).mpr x.property⟩⟩

/-- A distinguished standard tableau used to coordinatize a multiplicity space. -/
noncomputable def baseTableau (lam : Nat.Partition n) : SYT lam :=
  Classical.choice (syt_nonempty lam)

end LeanSF.QtKostka
