module

public import Papers.QtKostka.SpechtFactor
public import Papers.QtKostka.InducedBasis
public import Papers.QtKostka.InvariantCopies

/-!
# Uniqueness of the shape counts in Specht filtrations

Apply rank-nullity at every factor. For an induced permutation module
the number of factors of each shape is the ordinary Kostka number.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke Module
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}
    {P Q : Submodule (ColorField n) V} {μ : Nat.Partition n} {r k : ℕ} {α : Fin k → ℕ}

/-- A finite filtration with the given list of row Specht factors. -/
def SpechtFiltration (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (P : ℕ → Submodule (ColorField n) V) (shape : Fin r → Nat.Partition n) : Prop :=
  P 0 = ⊥ ∧ P r = ⊤ ∧ (∀ i, HeckeStable ρ (P i)) ∧
    ∀ i : Fin r, SpechtFactor ρ (P i.val) (P (i.val+1)) (shape i)

/-- Counting factors by shape agrees with the multiplicity measured by the Hom space. -/
theorem SpechtFiltration.count [Module.Finite (ColorField n) V]
    {P : ℕ → Submodule (ColorField n) V} {shape : Fin r → Nat.Partition n}
    (h : SpechtFiltration ρ P shape) (lam : Nat.Partition n) :
    (Finset.univ.filter (fun i => shape i = lam)).card = spechtMultiplicity ρ lam := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let c (t : ℕ) := finrank (ColorField n) ↥(P t ⊓ multiplicitySpace ρ lam)
  have hz : c 0 = 0 := by simp [c,h.1]
  have hr : c r = spechtMultiplicity ρ lam := by
    rw [spechtMultiplicity_eq,tableauMultiplicity]
    unfold c
    rw [h.2.1,top_inf_eq]
  have he : (∑ i : Fin r, c (i.val+1)) =
      (∑ i : Fin r, if lam = shape i then 1 else 0) + ∑ i : Fin r, c i.val := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (h.2.2.2 i).corner (h.2.2.1 _) lam
  have hc : (∑ i : Fin r, if lam = shape i then 1 else 0 : ℕ) =
      (Finset.univ.filter (fun i => shape i = lam)).card := by
    simp only [@eq_comm _ lam, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [← hr, ← hc]
  have hs : c r + ∑ i : Fin r, c i.val = ∑ i : Fin r, c (i.val+1) := by
    rw [Fin.sum_univ_eq_sum_range c,Fin.sum_univ_eq_sum_range (fun j => c (j+1)),
      add_comm,← Finset.sum_range_succ,Finset.sum_range_succ',hz, add_zero]
  exact Nat.add_right_cancel (he.symm.trans hs.symm)

/-- Every Specht filtration of a permutation module has the stated counts.
This covers any choice of the filtration, including any ordering of equal shapes. -/
theorem induced_filtration_count (hα : IsWeakComposition n α)
    {P : ℕ → Submodule (ColorField n) (InducedModule n α (tau n))}
    {shape : Fin r → Nat.Partition n}
    (h : SpechtFiltration (inducedAction n α (tau n)) P shape) (lam : Nat.Partition n) :
    (Finset.univ.filter (fun i => shape i = lam)).card = kostkaCount lam α := by
  let _ := Module.Finite.of_basis (inducedBasis hα (tau n))
  exact (h.count lam).trans (induced_spechtMultiplicity lam hα)

/-- The dimension calculation by the two Hom spaces of Frobenius reciprocity. -/
theorem induced_hom_dimension [Module.Finite (ColorField n) V]
    (ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V)
    (hα : IsWeakComposition n α) :
    finrank (ColorField n) (moduleInvariants α (tau n) ρ) =
      finrank (ColorField n) (heckeHom (inducedAction n α (tau n)) ρ) ∧
    finrank (ColorField n) (heckeHom (inducedAction n α (tau n)) ρ) =
      ∑ lam, kostkaCount lam α * spechtMultiplicity ρ lam := by
  have he := (inducedEvaluation α ρ).finrank_eq
  refine ⟨he.symm, he.trans ((finrank_moduleInvariants ρ hα).trans ?_)⟩
  exact Finset.sum_congr rfl fun _ _ => Nat.mul_comm _ _


end LeanSF.QtKostka
