module

public import Papers.QtKostka.Attack
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Inversions and the arm correction

Each arm cell of a descent contributes an actual inversion pair. A horizontal
inversion is used when available. Otherwise the cell to the right forms an
oblique inversion with the lower neighbor of the descent. These two cases
give disjoint kinds of pairs, and the preimage can be recovered in either case.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {A : Type*} [LinearOrder A]

/-- Arm length, the number of cells strictly to the right in the same row. -/
noncomputable def arm (μ : Nat.Partition n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (RightOf μ i)).card

/-- Leg length, the number of cells above in the same column. -/
noncomputable def leg (μ : Nat.Partition n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => colAt μ i = colAt μ j ∧ rowAt μ i < rowAt μ j).card

/-- Strict descents in the reading word. -/
noncomputable def descents (μ : Nat.Partition n) (w : Fin n → A) : Finset (Fin n) :=
  (descentDomain μ).filter fun i => w (lower μ i) < w i

/-- Weak descents, retaining equal entries across a vertical edge. -/
noncomputable def weakDescents (μ : Nat.Partition n) (w : Fin n → A) : Finset (Fin n) :=
  (descentDomain μ).filter fun i => w (lower μ i) ≤ w i

/-- The major index in the French convention. -/
noncomputable def majorIndex (μ : Nat.Partition n) (w : Fin n → A) : ℕ :=
  ∑ i ∈ descents μ w, (leg μ i + 1)

/-- The set of inversion pairs before subtracting the arm correction. -/
noncomputable def inversionPairs (μ : Nat.Partition n) (w : Fin n → A) :
    Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => Attacks μ p.1 p.2 ∧ w p.2 < w p.1

/-- Number I of inversions among attacking pairs. -/
noncomputable def inversionCount (μ : Nat.Partition n) (w : Fin n → A) : ℕ :=
  (inversionPairs μ w).card

/-- The arm correction, indexed by the actual cells to the right of a descent. -/
noncomputable def descentArms (μ : Nat.Partition n) (w : Fin n → A) :
    Finset (Fin n × Fin n) :=
  (descents μ w ×ˢ Finset.univ).filter fun p => RightOf μ p.1 p.2

/-- Summing arm lengths counts the indicated ordered pairs. -/
theorem card_descentArms (μ : Nat.Partition n) (w : Fin n → A) :
    (descentArms μ w).card = ∑ i ∈ descents μ w, arm μ i := by
  rw [descentArms, Finset.card_filter, Finset.sum_product]
  simp only [arm, Finset.card_filter]

/-- An arm pair selects a horizontal inversion or the corresponding oblique one. -/
noncomputable def armInversion (μ : Nat.Partition n) (w : Fin n → A) (p : Fin n × Fin n) :
    Fin n × Fin n := if w p.2 < w p.1 then p else (p.2, lower μ p.1)

variable {μ : Nat.Partition n} {w : Fin n → A}

/-- An arm pair includes the strict descent and a box to its right. -/
theorem mem_descentArms {p : Fin n × Fin n} :
    p ∈ descentArms μ w ↔ p.1 ∈ descentDomain μ ∧ w (lower μ p.1) < w p.1 ∧
      RightOf μ p.1 p.2 := by
  simp only [descentArms, descents, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    and_true, and_assoc]

/-- Membership can be checked directly on the ordered pair. -/
theorem mem_inversionPairs {p : Fin n × Fin n} :
    p ∈ inversionPairs μ w ↔ Attacks μ p.1 p.2 ∧ w p.2 < w p.1 := by
  simp only [inversionPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]

/-- Each chosen pair is an inversion, even for repeated entries. -/
theorem armInversion_mem {p : Fin n × Fin n} (hp : p ∈ descentArms μ w) :
    armInversion μ w p ∈ inversionPairs μ w := by
  obtain ⟨hi, hd, hr⟩ := mem_descentArms.mp hp
  rw [mem_inversionPairs, armInversion]
  split
  · exact ⟨.inl hr, ‹_›⟩
  · rename_i h
    have h1 := (lower_spec hi).1
    have h2 := (lower_spec hi).2
    exact ⟨.inr ⟨hr.1.symm.trans h1.symm, h2 ▸ hr.2⟩, hd.trans_le (le_of_not_gt h)⟩

/-- A horizontal output and an oblique output cannot agree. -/
theorem horizontal_ne_oblique {p q : Fin n × Fin n}
    (hp : p ∈ descentArms μ w) (hq : q ∈ descentArms μ w) :
    p ≠ (q.2, lower μ q.1) := by
  intro he
  have ep := (mem_descentArms.mp hp).2.2.1
  have eq := (mem_descentArms.mp hq).2.2.1
  have hl := (lower_spec (mem_descentArms.mp hq).1).1
  rw [he] at ep
  change rowAt μ q.2 = rowAt μ (lower μ q.1) at ep
  omega

/-- No inversion is used twice in the correction. -/
theorem armInversion_injOn (μ : Nat.Partition n) (w : Fin n → A) :
    Set.InjOn (armInversion μ w) ↑(descentArms μ w) := by
  intro p hp q hq h
  unfold armInversion at h
  split_ifs at h
  · exact h
  · exact (horizontal_ne_oblique hp hq h).elim
  · exact (horizontal_ne_oblique hq hp h.symm).elim
  · exact Prod.ext (lower_injective (mem_descentArms.mp hp).1 (mem_descentArms.mp hq).1
      (congrArg Prod.snd h)) (congrArg Prod.fst h)

/-- The subtraction defining inv is always exact in the natural numbers. -/
theorem arm_sum_le_inversionCount (μ : Nat.Partition n) (w : Fin n → A) :
    ∑ i ∈ descents μ w, arm μ i ≤ inversionCount μ w := by
  rw [← card_descentArms]
  exact Finset.card_le_card_of_injOn (armInversion μ w) (fun _ hp => armInversion_mem hp)
    (armInversion_injOn μ w)

/-- The inversion statistic with the descent-arm correction. -/
noncomputable def inversion (μ : Nat.Partition n) (w : Fin n → A) : ℕ :=
  inversionCount μ w - ∑ i ∈ descents μ w, arm μ i

/-- The exact additive identity behind the subtraction in Definition 1.4. -/
theorem inversion_add_arm (μ : Nat.Partition n) (w : Fin n → A) :
    inversion μ w + ∑ i ∈ descents μ w, arm μ i = inversionCount μ w :=
  Nat.sub_add_cancel (arm_sum_le_inversionCount μ w)

/-- Degree with a tail of length n minus the zero-based cutoff at each descent. -/
noncomputable def fillingDegree (μ : Nat.Partition n) (w : Fin n → A) : ℕ :=
  inversionCount μ w + ∑ i ∈ descents μ w, (n - cutoff μ i)

/-- The shift from the inversion statistic to degree for a prescribed descent set. -/
noncomputable def degreeShift (μ : Nat.Partition n) (D : Finset (Fin n)) : ℕ :=
  ∑ i ∈ D, (n - cutoff μ i + arm μ i)

/-- The major index prescribed by a descent set. -/
noncomputable def majorShift (μ : Nat.Partition n) (D : Finset (Fin n)) : ℕ :=
  ∑ i ∈ D, (leg μ i + 1)

/-- Additive form of the degree shift, with no truncated equality. -/
theorem inversion_add_shift (μ : Nat.Partition n) (w : Fin n → A) :
    inversion μ w + degreeShift μ (descents μ w) = fillingDegree μ w := by
  rw [degreeShift, Finset.sum_add_distrib, fillingDegree, ← inversion_add_arm]
  omega

/-- A nonempty degree and descent fiber has a nonnegative shifted exponent. -/
theorem degreeShift_le (μ : Nat.Partition n) (w : Fin n → A) :
    degreeShift μ (descents μ w) ≤ fillingDegree μ w := by
  rw [← inversion_add_shift]
  exact Nat.le_add_left _ _

/-- Both weight statistics of Equation (10). -/
theorem degree_budget (μ : Nat.Partition n) (w : Fin n → A) :
    inversion μ w = fillingDegree μ w - degreeShift μ (descents μ w) ∧
      majorIndex μ w = majorShift μ (descents μ w) := by
  rw [← inversion_add_shift, Nat.add_sub_cancel]
  exact ⟨rfl, rfl⟩

end LeanSF.QtKostka
