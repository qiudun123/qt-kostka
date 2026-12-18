module

public import Papers.QtKostka.EarlierFive
import Mathlib.Tactic.FinCases

/-!
# A finite listing certificate for the descent algorithm

A verified injective list of the right multinomial size enumerates
all output words. The initial multiset is obtained directly from the
indices that pass the degree test.
-/

@[expose] public section

namespace LeanSF.QtKostka

open YoungDiagram
open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n} {m k : ℕ} {α : Fin k → ℕ} {μ : Nat.Partition n}

/-- Certification using letter counts and the exact size. -/
noncomputable def enumerateOutput (lam : Nat.Partition n)
    (h : List.ofFn α = List.ofFn (partitionRow lam)) (s : Fin m → Fin n → Fin k)
    (hc : ∀ i, HasContent α (s i)) (hi : ∀ i j, s i = s j → i = j)
    (hα : IsWeakComposition n α) (hm : m = n.factorial / ∏ a, (α a).factorial) :
    Fin m ≃ OutputWord lam := by
  let f (i : Fin m) : ContentWords n α := ⟨s i,hc i⟩
  have hf : Function.Injective f := fun i j he => hi i j (congrArg Subtype.val he)
  have hcard : Fintype.card (Fin m) = Fintype.card (ContentWords n α) := by
    rw [Fintype.card_fin, card_contentWords hα, hm]
  exact (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hcard⟩)).trans
    (relabelContent n h)

/-- The numerical alphabet does not change after conversion to partition content. -/
theorem enumOutput_val (lam : Nat.Partition n)
    (h : List.ofFn α = List.ofFn (partitionRow lam)) (s : Fin m → Fin n → Fin k)
    (hc : ∀ i, HasContent α (s i)) (hi : ∀ i j, s i = s j → i = j)
    (hα : IsWeakComposition n α) (hm : m = n.factorial / ∏ a, (α a).factorial)
    (i : Fin m) (j : Fin n) :
    ((enumerateOutput lam h s hc hi hα hm i).val j).val = (s i j).val :=
  relabelContent_apply h ⟨s i,hc i⟩ j

/-- The correct fiber is given by the listed indices whenever the degree test agrees. -/
theorem enumOutput_fiber (e : Fin m ≃ OutputWord lam) (μ : Nat.Partition n) (d : ℕ)
    (S : Finset (Fin m)) (h : ∀ i, fillingDegree μ (e i).val = d ↔ i ∈ S) :
    (Finset.univ.filter fun w : OutputWord lam => fillingDegree μ w.val = d) =
      S.map e.toEmbedding := by
  ext w
  obtain ⟨i,rfl⟩ := e.surjective w
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), h]
  exact (Finset.mem_map' e.toEmbedding).symm

/-- Read the descent multiset from precisely those indices. -/
theorem enumOutput_input (e : Fin m ≃ OutputWord lam) (μ : Nat.Partition n) (d : ℕ)
    (S : Finset (Fin m)) (h : ∀ i, fillingDegree μ (e i).val = d ↔ i ∈ S) :
    descentInput μ d lam = S.val.map (fun i => descents μ (e i).val) := by
  rw [descentInput, enumOutput_fiber e μ d S h, Finset.map_val, Multiset.map_map]
  rfl

end LeanSF.QtKostka
