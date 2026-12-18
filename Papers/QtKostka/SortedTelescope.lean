module

public import Papers.QtKostka.SortedRelations

/-!
# The explicit telescope in Lemma 5.1

Lists of adjacent positions record the successive words, starting
with the given one. The sum is over the list of all the successive
differences, including repetitions and the empty list.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k l : ℕ} {α : Fin k → ℕ} {β : Fin l → ℕ}
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Act in chronological order on a word of prescribed content. -/
def stepSequence (w : ContentWords n α) : List (Fin (n-1)) → ContentWords n α
  | [] => w
  | i :: r => stepSequence (wordStep i w) r

/-- The list of successive differences in the displayed telescope. -/
noncomputable def successiveDifferences (B : Module.Basis (ContentWords n α) R V)
    (w : ContentWords n α) : List (Fin (n-1)) → List V
  | [] => []
  | i :: r => (B w - B (wordStep i w)) :: successiveDifferences B (wordStep i w) r

/-- The sum for any such path is the endpoint difference. -/
theorem successiveDifferences_sum (B : Module.Basis (ContentWords n α) R V)
    (w : ContentWords n α) (r : List (Fin (n-1))) :
    (successiveDifferences B w r).sum = B w - B (stepSequence w r) := by
  induction r generalizing w with
  | nil => rw [successiveDifferences, List.sum_nil, stepSequence, sub_self]
  | cons i r ih => rw [successiveDifferences, List.sum_cons, ih, stepSequence, sub_add_sub_cancel]

/-- The sorted word can be reached by internal exchanges, each dropping one inversion. -/
theorem blockSort_path (hβ : IsWeakComposition n β) (w : ContentWords n α) :
    ∃ r : List (Fin (n-1)), (∀ i ∈ r, Internal β i) ∧ stepSequence w r = blockSort β w ∧
      ordinaryInversions (blockSort β w).val + r.length = ordinaryInversions w.val := by
  induction w using blockWord_induction β with
  | done x hx => exact ⟨[],by simp,by rw [stepSequence, blockSort_fixed hβ hx],
      by rw [blockSort_fixed hβ hx, List.length_nil, Nat.add_zero]⟩
  | step x i hi hf ih =>
    obtain ⟨r,hr,he,hl⟩ := ih
    rw [blockSort_step hβ hi] at he hl
    refine ⟨i::r, ?_, he, ?_⟩
    · intro j hj
      exact (List.mem_cons.mp hj).elim (fun e => e.symm ▸ hi) (hr j)
    · rw [List.length_cons, ← Nat.add_assoc, hl, wordStep_fall hf]

/-- The precise sum for a sorting sequence of a given word. -/
theorem sorting_telescope (hβ : IsWeakComposition n β)
    (B : Module.Basis (ContentWords n α) R V) (w : ContentWords n α) :
    ∃ r : List (Fin (n-1)), (∀ i ∈ r, Internal β i) ∧ stepSequence w r = blockSort β w ∧
      B w - B (blockSort β w) = (successiveDifferences B w r).sum := by
  obtain ⟨r,hr,he,_⟩ := blockSort_path hβ w
  exact ⟨r,hr,he,by rw [successiveDifferences_sum, he]⟩

end LeanSF.QtKostka
