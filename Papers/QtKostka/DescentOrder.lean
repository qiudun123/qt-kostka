module

public import Papers.QtKostka.Complement
public import Mathlib.Order.PiLex

/-!
# The two orders on standard fillings

The binary descent word is padded by zeros on the bottom row. This is
equivalent to using just the nonbottom positions. Ties are broken by the
positions of the letters read in decreasing order, with larger position
tuples first.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {μ : Nat.Partition n} {D E : Finset (Fin n)}

/-- Binary descent word, with membership recorded by one. -/
def descentKey (D : Finset (Fin n)) : Lex (Fin n → ℕ) :=
  toLex (fun i => if i ∈ D then 1 else 0)

/-- The binary word determines the descent set. -/
theorem descentKey_injective (n : ℕ) :
    Function.Injective (descentKey (n := n)) := by
  intro D E h
  ext i
  have e := congrFun (toLex.injective h) i
  by_cases hi : i ∈ D <;> by_cases hj : i ∈ E <;> simp [hi, hj] at e ⊢

/-- Exact first-difference criterion in Definition 1.8. -/
theorem descentKey_lt_iff :
    descentKey D < descentKey E ↔
      ∃ i, (∀ j, j < i → (j ∈ D ↔ j ∈ E)) ∧ i ∉ D ∧ i ∈ E := by
  change (∃ i : Fin n, (∀ j : Fin n, j < i →
    (if j ∈ D then 1 else 0 : ℕ) = (if j ∈ E then 1 else 0)) ∧
      (if i ∈ D then 1 else 0 : ℕ) < (if i ∈ E then 1 else 0)) ↔ _
  apply exists_congr
  intro i
  apply and_congr
  · apply forall_congr'
    intro j
    by_cases hj : j ∈ D <;> by_cases he : j ∈ E <;> simp [hj, he]
  · by_cases hi : i ∈ D <;> by_cases he : i ∈ E <;> simp [hi, he]

/-- Inclusion of subsets implies weakly increasing binary order. -/
theorem descentKey_mono (h : D ⊆ E) : descentKey D ≤ descentKey E := by
  by_contra! he
  obtain ⟨_, _, hx, hy⟩ := descentKey_lt_iff.mp he
  exact hx (h hy)

/-- Complementation reverses the first difference of two valid descent words. -/
theorem complementDescents_lt_of_lt (hD : D ⊆ descentDomain μ)
    (h : descentKey E < descentKey D) :
    descentKey (complementDescents μ D) < descentKey (complementDescents μ E) := by
  obtain ⟨i, hf, hi, hj⟩ := descentKey_lt_iff.mp h
  apply descentKey_lt_iff.mpr
  refine ⟨i, ?_, ?_, Finset.mem_sdiff.mpr ⟨hD hj, hi⟩⟩
  · intro j hji
    simp only [complementDescents, Finset.mem_sdiff, hf j hji]
  · exact fun hm => (Finset.mem_sdiff.mp hm).2 hj

/-- The full order reversal, in both directions. -/
theorem complementDescents_lt_iff (hE : E ⊆ descentDomain μ) (hD : D ⊆ descentDomain μ) :
    descentKey (complementDescents μ D) < descentKey (complementDescents μ E) ↔
      descentKey E < descentKey D := by
  refine ⟨fun h => ?_, complementDescents_lt_of_lt hD⟩
  have he : complementDescents μ E ⊆ descentDomain μ := Finset.sdiff_subset
  have := complementDescents_lt_of_lt he h
  rwa [complementDescents_twice hE, complementDescents_twice hD] at this

/-- The last label's position first, then the next-to-last, and so on. -/
def positionKey (T : StandardWord n) : Lex (Fin n → Fin n) :=
  toLex (fun i => T.symm i.rev)

/-- The sequence of positions identifies a standard word. -/
theorem positionKey_injective (n : ℕ) : Function.Injective (positionKey (n := n)) := by
  intro T S h
  have he : T.symm = S.symm := by
    apply Equiv.ext
    intro i
    have ht := congrFun (toLex.injective h) i.rev
    simpa only [Fin.rev_rev] using ht
  exact congrArg Equiv.symm he

/-- The key implements the total order of Definition 3.5. -/
noncomputable def fillingKey (μ : Nat.Partition n) (T : StandardWord n) :
    Lex (Fin n → ℕ) ×ₗ (Lex (Fin n → Fin n))ᵒᵈ :=
  toLex (descentKey (descents μ T), OrderDual.toDual (positionKey T))

/-- Comparison by increasing descent word and then decreasing position word. -/
theorem fillingKey_lt_iff (μ : Nat.Partition n) (T S : StandardWord n) :
    fillingKey μ T < fillingKey μ S ↔
      descentKey (descents μ T) < descentKey (descents μ S) ∨
        descents μ T = descents μ S ∧ positionKey S < positionKey T := by
  rw [fillingKey, fillingKey, Prod.Lex.toLex_lt_toLex]
  exact or_congr Iff.rfl (and_congr (descentKey_injective n).eq_iff Iff.rfl)

/-- The full order distinguishes all standard fillings. -/
theorem fillingKey_injective (μ : Nat.Partition n) : Function.Injective (fillingKey μ) := by
  intro T S h
  exact positionKey_injective n
    (OrderDual.toDual.injective (congrArg Prod.snd (toLex.injective h)))

/-- The total order on standard words using both keys. -/
noncomputable abbrev fillingOrder (μ : Nat.Partition n) : LinearOrder (StandardWord n) :=
  LinearOrder.lift' (fillingKey μ) (fillingKey_injective μ)

/-- On a fixed descent fiber, the position tuple alone decides the order. -/
noncomputable abbrev fiberOrder (μ : Nat.Partition n) (D : Finset (Fin n)) :
    LinearOrder (DescentFiber μ D) :=
  LinearOrder.lift' (fun T : DescentFiber μ D => OrderDual.toDual (positionKey T.val))
    (fun _ _ h => Subtype.ext (positionKey_injective n (OrderDual.toDual.injective h)))

end LeanSF.QtKostka
