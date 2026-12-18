module

public import Papers.QtKostka.TableauBijection

/-!
# The odd words indexed by a single standard tableau

For content equal to the shape the first stage sends the unique
semistandard tableau paired with an arbitrary standard tableau
bijectively onto the output of the incidence algorithm.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ}

/-- The semistandard tableau of equal shape and content. -/
noncomputable def rowTableau (lam : Nat.Partition n) : SSYT lam (partitionRow lam) :=
  (Fintype.card_eq_one_iff.mp (paddedTableau_card (paddedContent_rows lam))).choose

/-- Uniqueness needed to recover the pair from its standard tableau. -/
theorem eq_rowTableau (x : SSYT lam (partitionRow lam)) : x = rowTableau lam :=
  (Fintype.card_eq_one_iff.mp (paddedTableau_card (paddedContent_rows lam))).choose_spec x

/-- The first matching specialized to equal shape and content. -/
noncomputable def tableauWord (μ : Nat.Partition n) (x : SYT lam) : ↥(oddWords lam μ) :=
  ⟨tableauMatch μ (rows_total lam) ⟨lam,rowTableau lam,x⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (tableauMatch_odd μ (rows_total lam) (paddedContent_rows lam) ⟨lam,rowTableau lam,x⟩).mpr
        rfl⟩⟩

/-- Different standard tableaux give different words and every odd word occurs. -/
theorem tableauWord_bijective (lam μ : Nat.Partition n) :
    Function.Bijective (tableauWord (lam := lam) μ) := by
  constructor
  · intro x y h
    have he : (⟨lam,rowTableau lam,x⟩ : TableauPairs n (partitionRow lam)) =
        ⟨lam,rowTableau lam,y⟩ :=
      (tableauMatch μ (rows_total lam)).injective (congrArg Subtype.val h)
    exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj he).2)
  · intro w
    obtain ⟨p,hp⟩ := (tableauMatch μ (rows_total lam)).surjective w.val
    have he : p.1 = lam := by
      apply (tableauMatch_odd μ (rows_total lam) (paddedContent_rows lam) p).mp
      rw [hp]
      exact (Finset.mem_filter.mp w.property).2
    obtain ⟨ρ,S,T⟩ := p
    change ρ = lam at he
    subst ρ
    rw [eq_rowTableau S] at hp
    exact ⟨T,Subtype.ext hp⟩

/-- The required restriction of the bijection. -/
noncomputable def oddTableauEquiv (lam μ : Nat.Partition n) :
    SYT lam ≃ ↥(oddWords lam μ) :=
  Equiv.ofBijective _ (tableauWord_bijective lam μ)

/-- Both statistics on the restricted bijection. -/
theorem oddTableauEquiv_stat (μ : Nat.Partition n) (x : SYT lam) :
    fillingDegree μ (oddTableauEquiv lam μ x).val.val = cocharge x ∧
      descents μ (oddTableauEquiv lam μ x).val.val = tableauD μ x :=
  Prod.mk.inj (tableauMatch_stat μ (rows_total lam) ⟨lam,rowTableau lam,x⟩)

end LeanSF.QtKostka
