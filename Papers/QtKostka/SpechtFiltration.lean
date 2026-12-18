module

public import Papers.QtKostka.FiltrationCount
public import Papers.QtKostka.SpechtRanks

/-!
# A Specht filtration for any prescribed order of summands

Use the equivariant coordinates to form the submodules supported
on successively longer prefixes. Evaluation at the new coordinate
is the required quotient map to the original row Specht module.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke Module
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {V : Type*} [AddCommGroup V] [Module (ColorField n) V]
    {ρ : Hecke n (tau n) →ₐ[ColorField n] Module.End (ColorField n) V}
    {P Q : Submodule (ColorField n) V} {μ : Nat.Partition n} {r k : ℕ} {α : Fin k → ℕ} {m : Nat.Partition n → ℕ}

/-- The vectors supported on the first t copies of a split representation. -/
noncomputable def copyPrefix (e : V ≃ₗ[ColorField n] SpechtCopies m)
    (σ : CopyIndex m ≃ Fin r) (t : ℕ) : Submodule (ColorField n) V where
  carrier := {v | ∀ j : CopyIndex m, t ≤ (σ j).val → e v j.1 j.2 = 0}
  zero_mem' := by intro j _; rw [map_zero]; rfl
  add_mem' := by
    intro v w hv hw j hj
    rw [map_add, Pi.add_apply, Pi.add_apply,hv j hj,hw j hj,add_zero]
  smul_mem' := by
    intro c v hv j hj
    rw [map_smul,Pi.smul_apply,Pi.smul_apply,hv j hj,smul_zero]

/-- Each coordinate gives the corresponding Specht factor, regardless of the ordering. -/
theorem copyPrefix_factor (e : V ≃ₗ[ColorField n] SpechtCopies m)
    (he : ∀ a v ν j, e (ρ a v) ν j = spechtAction ν a (e v ν j))
    (σ : CopyIndex m ≃ Fin r) (i : Fin r) :
    SpechtFactor ρ (copyPrefix e σ i.val) (copyPrefix e σ (i.val+1)) (σ.symm i).1 := by
  let a := σ.symm i
  have ha : σ a = i := σ.apply_symm_apply i
  let E := e.trans (flattenCopies m)
  let p : copyPrefix e σ (i.val+1) →ₗ[ColorField n] SpechtSpace a.1 :=
    (LinearMap.proj a).comp (E.toLinearMap.comp (copyPrefix e σ (i.val+1)).subtype)
  refine ⟨fun _ hv j hj => hv j (by omega), p,?_,?_,?_⟩
  · intro y
    let v := E.symm (Pi.single a y)
    have hv : E v = Pi.single a y := E.apply_symm_apply _
    have hm : v ∈ copyPrefix e σ (i.val+1) := by
      intro j hj
      have hn : j ≠ a := by
        rintro rfl
        rw [ha] at hj
        omega
      change E v j = 0
      rw [hv,Pi.single_eq_of_ne hn]
    refine ⟨⟨v,hm⟩,?_⟩
    change E v a = y
    rw [hv,Pi.single_eq_same]
  · intro v
    change e v.val a.1 a.2 = 0 ↔ _
    constructor
    · intro h j hj
      rcases hj.eq_or_lt with h' | h'
      · have heq : j = a := σ.injective ((Fin.ext h'.symm).trans ha.symm)
        subst j
        exact h
      · exact v.property j h'
    · exact fun h => h a (by rw [ha])
  · exact fun b v _ => he b v.val a.1 a.2

/-- Filtering a split module in any order gives the indicated Specht filtration. -/
theorem copyPrefix_filtration (e : V ≃ₗ[ColorField n] SpechtCopies m)
    (he : ∀ a v ν j, e (ρ a v) ν j = spechtAction ν a (e v ν j))
    (σ : CopyIndex m ≃ Fin r) :
    SpechtFiltration ρ (copyPrefix e σ) (fun i => (σ.symm i).1) := by
  refine ⟨?_,?_,?_,copyPrefix_factor e he σ⟩
  · apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    apply e.injective
    rw [map_zero]
    exact funext fun ν => funext fun j => hv ⟨ν,j⟩ (Nat.zero_le _)
  · apply eq_top_iff.mpr
    exact fun _ _ j hj => ((σ j).isLt.not_ge hj).elim
  · intro t b v hv j hj
    rw [he, hv j hj, map_zero]

/-- Every permutation module has a Specht filtration with the prescribed counts.
The assertion includes weak compositions with zero blocks. -/
theorem induced_specht_filtration (hα : IsWeakComposition n α) :
    ∃ (r : ℕ) (P : ℕ → Submodule (ColorField n) (InducedModule n α (tau n)))
      (shape : Fin r → Nat.Partition n), SpechtFiltration (inducedAction n α (tau n)) P shape ∧
      ∀ lam, (Finset.univ.filter (fun i => shape i = lam)).card = kostkaCount lam α := by
  obtain ⟨e,he⟩ := youngRule hα
  have h := copyPrefix_filtration (ρ := inducedAction n α (tau n)) e he (Fintype.equivFin _)
  exact ⟨_,_,_,h,induced_filtration_count hα h⟩


end LeanSF.QtKostka
