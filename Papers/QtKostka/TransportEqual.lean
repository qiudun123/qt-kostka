module

public import Papers.QtKostka.WordTransport

/-!
# Transport at equal adjacent letters

In a sorted word a tie lies inside a prescribed block. Pass a tie
through the next descent by a commuting square or a braid. At the
shorter word the equality of entries is still present, so the
parabolic eigenvector relation applies inductively.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n k : ℕ} {α : Fin k → ℕ} {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {t : R} {U : Fin (n-1) → Module.End R V} {i : Fin (n-1)} {w : ContentWords n α} {v : V}

/-- Transport of the internal eigenvalue to every tie of a word. -/
theorem wordTransport_equal (hu : TypeAHecke.Relations n t U) (hv : BlockFixed α t U v)
    (hi : w.val (smallLetter i) = w.val (largeLetter i)) :
    U i (wordTransport U v w) = t • wordTransport U v w := by
  suffices aux : ∀ m, ∀ w : ContentWords n α, ordinaryInversions w.val = m →
      ∀ i, w.val (smallLetter i) = w.val (largeLetter i) →
        U i (wordTransport U v w) = t • wordTransport U v w from aux _ w rfl i hi
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro x hx a ha
    by_cases hn : (adjacentFalls x.val).Nonempty
    · let b := nextFall hn
      have hb : x.val (largeLetter b) < x.val (smallLetter b) := (nextFall_spec hn).1
      have he : a ≠ b := by
        intro hab
        rw [hab] at ha
        exact hb.ne ha.symm
      have hb' := (wordStep_less hb).trans_eq hx
      rw [wordTransport_fall hu v hb]
      rcases steps_cases he with hd | hd
      · have ha' : (wordStep b x).val (smallLetter a) = (wordStep b x).val (largeLetter a) := by
          rw [(hd.entries x).1, (hd.entries x).2, ha]
        rw [hd.operators hu, ih _ hb' _ rfl a ha', map_smul]
      · have ha' := hd.next_fall ha.ge hb
        have ht := hd.last_equal ha
        rw [wordTransport_fall hu v ha', hd.operators hu,
          ih _ ((wordStep_less ha').trans hb') _ rfl b ht, map_smul, map_smul]
    · rw [adjacentFalls_nonempty, not_lt, Nat.le_zero, ordinaryInversions_eq_zero_iff] at hn
      have he := eq_sortedContent x hn
      rw [he] at ha ⊢
      rw [wordTransport_sorted]
      exact hv a ((sortedContent_equal _ a).mp ha)

/-- Quadratic relation evaluated at a vector of the representation. -/
theorem generator_square_apply (hu : TypeAHecke.Relations n t U) (i : Fin (n-1)) (v : V) :
    U i (U i v) = (t-1) • U i v + t • v := by
  have he := DFunLike.congr_fun (hu.1 i) v
  rw [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply] at he
  exact he

/-- Transport satisfies all three branches in (63) for any parabolic eigenvector. -/
theorem wordTransport_rule (hu : TypeAHecke.Relations n t U) (hv : BlockFixed α t U v)
    (i : Fin (n-1)) (w : ContentWords n α) :
    U i (wordTransport U v w) = wordRule t (w.val (smallLetter i)) (w.val (largeLetter i))
      (wordTransport U v w) (wordTransport U v (wordStep i w)) := by
  rcases lt_trichotomy (w.val (smallLetter i)) (w.val (largeLetter i)) with h | h | h
  · rw [wordRule_lt t h, wordTransport_rise hu v h]
  · rw [h, wordRule_eq]
    exact wordTransport_equal hu hv h
  · rw [wordRule_gt t h, wordTransport_fall hu v h, generator_square_apply hu]

end LeanSF.QtKostka
