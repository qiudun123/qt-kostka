module

public import Papers.QtKostka.IncidenceTable

/-!
# Conservation of exponent weight in Step 3

Every occurrence, including an extra copy of a transposed pair,
has the original weight. Grouping terms or dropping repeated entries
is unnecessary for the conservation statement.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- Extending the two-position equality to the full sequence. -/
theorem exchangeExponent_weight (i : Fin (n-1)) (e : Fin n → ℕ) {j : ℕ}
    (hj : j ∈ exchangeInterval i e) : exponentSum (exchangeExponent i e j) = exponentSum e := by
  let s := ({smallLetter i,largeLetter i} : Finset (Fin n))
  have hc : ∑ a ∈ sᶜ, exchangeExponent i e j a = ∑ a ∈ sᶜ, e a := by
    apply Finset.sum_congr rfl
    intro a ha
    have h := Finset.mem_compl.mp ha
    simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact (exchangeExponent_spec i e j).2.2 a h.1 h.2
  unfold exponentSum
  rw [← Finset.sum_add_sum_compl s, ← Finset.sum_add_sum_compl s e, hc]
  exact congrArg (· + ∑ a ∈ sᶜ, e a) (by
    simpa [s,(smallLetter_lt i).ne] using exchangeExponent_sum i e hj)

/-- Both branches of a single exchange preserve the weight. -/
theorem exchangeOutputs_weight {i : Fin (n-1)} {p r : ColoredTerm n}
    (hr : r ∈ exchangeOutputs i p) : exponentSum r.1 = exponentSum p.1 := by
  rcases List.mem_cons.mp hr with h | h
  · subst r
    exact Equiv.sum_comp (positionSwap i) p.1
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
  have he := exchangeExponent_weight i p.1 (Finset.mem_toList.mp hj)
  simp only [exchangeChoices, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact he

/-- For each occurrence after the pass, an original pair of the same weight exists. -/
theorem exchangePass_weight (r : List (Fin (n-1))) (l : List (ColoredTerm n))
    {p : ColoredTerm n} (hp : p ∈ exchangePass r l) :
    ∃ p' ∈ l, exponentSum p.1 = exponentSum p'.1 := by
  induction r generalizing p with
  | nil => exact ⟨p,hp,rfl⟩
  | cons i r ih =>
    obtain ⟨p',hm,he⟩ := List.mem_flatMap.mp hp
    obtain ⟨q,hq,h⟩ := ih hm
    exact ⟨q,hq,(exchangeOutputs_weight he).trans h⟩

/-- The weight of the original U exponent is also the column cost. -/
theorem upperTerms_weight (lam : Nat.Partition n)
    {e : Admissible n (partitionRow lam.conjugate)} {z : Color n} {p : ColoredTerm n}
    (hp : p ∈ upperTerms lam e z) : exponentSum p.1 = admissibleWeight e := by
  obtain ⟨r,hr,h⟩ := exchangePass_weight (sortingSteps lam) (initialTerms e z) hp
  exact h.trans ((mem_initialTerms (rows_total _) e z r).mp hr).1.weight

/-- Every term costs its weight on the U side and one more on the L side. -/
theorem columnTerms_weight {C : TableColumn lam} {p : ColoredTerm n}
    (hp : p ∈ columnTerms C) :
    columnCost C = exponentSum p.1 + (Sum.elim (fun _ => 1) (fun _ => 0) C.1 : ℕ) := by
  obtain ⟨e | e,z⟩ := C
  · rw [columnTerms, List.mem_singleton] at hp
    subst p
    exact Nat.add_comm _ _
  · exact (upperTerms_weight lam hp).symm

end LeanSF.QtKostka
