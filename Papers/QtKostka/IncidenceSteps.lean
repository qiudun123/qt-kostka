module

public import Papers.QtKostka.ColoredExchange

/-!
# The three steps before the final placement

Each distinct rearrangement starts with one copy of the same color.
The recorded indices are then processed in reverse order. No step
between the rearrangement and the final discard removes duplicates.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ}

/-- Step 1, starting from the distinct rearrangements within the indicated blocks. -/
noncomputable def initialTerms (e : Admissible n α) (z : Color n) : List (ColoredTerm n) :=
  (rearrangements e).toList.map fun u => (artinPowers u, z)

/-- Every rearranged sequence of the original color appears. -/
theorem mem_initialTerms (hα : IsWeakComposition n α) (e : Admissible n α)
    (z : Color n) (p : ColoredTerm n) :
    p ∈ initialTerms e z ↔ Rearranges α (artinPowers e.val) p.1 ∧ p.2 = z := by
  rw [initialTerms, List.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨mem_rearrangements.mp (Finset.mem_toList.mp hu), rfl⟩
  · intro h
    obtain ⟨u, hu, he⟩ := rearrangements_complete hα e h.1
    exact ⟨u, Finset.mem_toList.mpr hu, Prod.ext he h.2.symm⟩

/-- Equal entries do not introduce multiplicities in Step 1. -/
theorem initialTerms_nodup (e : Admissible n α) (z : Color n) : (initialTerms e z).Nodup :=
  (Finset.nodup_toList _).map
    (show Function.Injective (fun u : ArtinExponent n => (artinPowers u, z)) from
      fun _ _ h => artinPowers_injective n (congrArg Prod.fst h))

/-- Before the exchanges, the value is exactly the colored block polynomial. -/
theorem initialTerms_value (μ : Nat.Partition n) (e : Admissible n α) (z : Color n) :
    termValue μ (initialTerms e z) = colorPower z • blockValue μ e := by
  rw [termValue, initialTerms, List.map_map, Finset.sum_map_toList]
  funext T
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coloredBlock_sum]
  rfl

/-- Step 3 applied to every pair, starting with the last recorded position. -/
noncomputable def exchangePass : List (Fin (n-1)) → List (ColoredTerm n) → List (ColoredTerm n)
  | [], ps => ps
  | i :: r, ps => (exchangePass r ps).flatMap (exchangeOutputs i)

/-- This recursion runs through the reversed list in chronological order. -/
theorem exchangePass_reverse (r : List (Fin (n-1))) (ps : List (ColoredTerm n)) :
    exchangePass r ps =
      r.reverse.foldl (fun qs i => qs.flatMap (exchangeOutputs i)) ps := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [exchangePass, List.reverse_cons, List.foldl_append, ih]
    rfl

/-- This procedure acts separately on every term, preserving its multiplicity. -/
theorem exchangePass_append (r : List (Fin (n-1))) (ps qs : List (ColoredTerm n)) :
    exchangePass r (ps ++ qs) = exchangePass r ps ++ exchangePass r qs := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [exchangePass, ih, List.flatMap_append, exchangePass, exchangePass]

/-- The full multiset for a U column before the discard test. -/
noncomputable def upperTerms (lam : Nat.Partition n)
    (e : Admissible n (partitionRow lam.conjugate)) (z : Color n) : List (ColoredTerm n) :=
  exchangePass (sortingSteps lam) (initialTerms e z)

end LeanSF.QtKostka
