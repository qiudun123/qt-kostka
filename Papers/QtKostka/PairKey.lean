module

public import Papers.QtKostka.PreferredCounts

/-!
# Reading orders on the paired objects

Use increasing shape, then the reading word of the standard tableau,
then the reading word of the semistandard tableau. On the first list
both the shape and the semistandard tableau are predetermined.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ} {d : ℕ} {D : Finset (Fin n)}

/-- The lexicographic key specified in the second matching. -/
def pairKey (p : TableauPairs n α) :
    Lex (Fin n → ℕ) ×ₗ (Lex (Fin n → Fin n) ×ₗ Lex (Fin n → Fin k)) :=
  toLex (shapeKey p.1,toLex (tableauKey p.2.2,toLex p.2.1.val.val))

/-- The key determines the shape, then both entries of the pair. -/
theorem pairKey_injective (n : ℕ) (α : Fin k → ℕ) :
    Function.Injective (pairKey (n := n) (α := α)) := by
  rintro ⟨ρ,S,T⟩ ⟨ν,U,V⟩ he
  have hs : ρ = ν := shapeKey_injective n (congrArg Prod.fst (toLex.injective he))
  subst ν
  have ht := toLex.injective (congrArg Prod.snd (toLex.injective he))
  have hT : T = V := tableauKey_injective ρ (congrArg Prod.fst ht)
  have hS : S = U := Subtype.ext (Subtype.ext (toLex.injective (congrArg Prod.snd ht)))
  subst U V
  rfl

/-- On the first list exactly the reading word of the standard tableau is compared. -/
theorem first_pairKey_lt (h : PaddedContent lam α)
    (S U : SSYT lam α) (T V : SYT lam) :
    pairKey (n := n) (α := α) ⟨lam,S,T⟩ < pairKey (n := n) (α := α) ⟨lam,U,V⟩ ↔
      tableauKey T < tableauKey V := by
  obtain ⟨x,hx⟩ := Fintype.card_eq_one_iff.mp (paddedTableau_card h)
  rw [hx S,hx U]
  simp only [pairKey, Prod.Lex.toLex_lt_toLex, true_and]
  refine ⟨?_,fun ht => .inr (.inl ht)⟩
  rintro (hf | ht | ⟨_,hf⟩)
  · exact (lt_irrefl (shapeKey lam) hf).elim
  · exact ht
  · exact (lt_irrefl (toLex x.val.val) hf).elim

/-- The source order on a single fiber. -/
noncomputable abbrev pairLevelOrder (μ : Nat.Partition n) (α : Fin k → ℕ)
    (d : ℕ) (D : Finset (Fin n)) : LinearOrder (PairLevel μ α d D) :=
  LinearOrder.lift' (fun p => pairKey p.val) ((pairKey_injective n α).comp Subtype.val_injective)

/-- The target order uses the specified standardization and filling order. -/
noncomputable abbrev wordLevelOrder (μ : Nat.Partition n) (α : Fin k → ℕ)
    (d : ℕ) (D : Finset (Fin n)) : LinearOrder (WordLevel μ α d D) :=
  LinearOrder.lift' (fun w => fillingKey μ (standardize w.val.val))
    (((fillingKey_injective μ).comp (standardize_injective n α)).comp Subtype.val_injective)

end LeanSF.QtKostka
