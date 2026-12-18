module

public import Papers.QtKostka.TComparison

/-!
# Counting the change of attacking inversions

All incoming attacks at the chosen cell cease to be inversions, and
all outgoing attacks become inversions. Compare the two totals before
subtracting the arm correction.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField SignedAlphabet
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ ρ : Nat.Partition n} {k : ℕ} {w : Fin n → Fin k} {u v x : Fin n}

/-- Incoming attacks at the distinguished reading position. -/
noncomputable def incoming (μ : Nat.Partition n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => Attacks μ i u

/-- Outgoing attacks from this position. -/
noncomputable def outgoing (μ : Nat.Partition n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (Attacks μ u)

/-- Compare each ordered pair of cells separately, with no sign choice on the other endpoint. -/
theorem IsTChoice.pair_compare (h : IsTChoice μ w u) (b : Fin n → Bool)
    (hb : b u = false) (i j : Fin n) :
    (if Attacks μ i j ∧ tRank w (flipSign u b) j < tRank w (flipSign u b) i then 1 else 0) +
      (if j = u then if Attacks μ i j then 1 else 0 else 0) =
    (if Attacks μ i j ∧ tRank w b j < tRank w b i then 1 else 0) +
      (if i = u then if Attacks μ i j then 1 else 0 else 0) := by
  by_cases ha : Attacks μ i j
  · have hij := ((attacks_iff _ _ _).mp ha).1
    by_cases hi : i = u
    · subst i
      simp [ha, hij.ne', tRank_after (flipSign u b) hij (h.attack_le ha),
        tRank_after b hij (h.attack_le ha), flipSign_self, hb]
    by_cases hj : j = u
    · subst j
      simp [ha, hi, h.before (flipSign u b) hij, h.before b hij, flipSign_self, hb]
    simp [tRank_unaffected (w := w) b hi hj hij,hi,hj]
  · simp [ha]

/-- The difference before arm correction is the difference of the two attack counts. -/
theorem IsTChoice.inversionCount_change (h : IsTChoice μ w u) (b : Fin n → Bool)
    (hb : b u = false) :
    inversionCount μ (tRank w (flipSign u b)) + (incoming μ u).card =
      inversionCount μ (tRank w b) + (outgoing μ u).card := by
  have hi : (incoming μ u).card =
      ∑ i : Fin n, ∑ j : Fin n, if j = u then if Attacks μ i j then 1 else 0 else 0 := by
    simp only [incoming, Finset.card_filter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have ho : (outgoing μ u).card =
      ∑ i : Fin n, ∑ j : Fin n, if i = u then if Attacks μ i j then 1 else 0 else 0 := by
    rw [Finset.sum_comm]
    simp only [outgoing, Finset.card_filter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hi, ho, inversionCount, inversionCount, inversionPairs, inversionPairs, Finset.card_filter,
    Finset.card_filter, Finset.sum_product, Finset.sum_product, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => h.pair_compare b hb i j

end LeanSF.QtKostka
