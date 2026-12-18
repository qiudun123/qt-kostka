module

public import Papers.QtKostka.ExchangeAction

/-!
# Two Hecke representations on all fillings

A Boolean parameter selects the ordered pair of letters. False is S
and true is the operator with a hat. The generators are indexed by
Fin (n-1), so empty alphabets need no exceptional operator.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ}

/-- The smaller letter in an adjacent pair. -/
def smallLetter (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

/-- The larger letter in an adjacent pair. -/
def largeLetter (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

/-- The two letters are consecutive in the standard alphabet. -/
theorem smallLetter_lt (i : Fin (n - 1)) : smallLetter i < largeLetter i :=
  Nat.lt_succ_self i.val

/-- First argument of the ordered exchange. -/
def fromLetter (rev : Bool) (i : Fin (n - 1)) : Fin n :=
  if rev then largeLetter i else smallLetter i

/-- Second argument of the ordered exchange. -/
def toLetter (rev : Bool) (i : Fin (n - 1)) : Fin n :=
  if rev then smallLetter i else largeLetter i

/-- In either orientation the two arguments differ. -/
theorem fromLetter_ne (rev : Bool) (i : Fin (n - 1)) :
    fromLetter rev i ≠ toLetter rev i := by
  cases rev
  · exact (smallLetter_lt i).ne
  · exact (smallLetter_lt i).ne'

/-- The neighboring filling itself does not depend on the orientation. -/
theorem switch_ordered (rev : Bool) (i : Fin (n - 1)) (T : StandardWord n) :
    switchLetters (fromLetter rev i) (toLetter rev i) T =
    switchLetters (smallLetter i) (largeLetter i) T := by
  cases rev
  · rfl
  · change T.trans (Equiv.swap (largeLetter i) (smallLetter i)) = _
    rw [Equiv.swap_comm]
    rfl

variable {K : Type*} [Field K]

/-- The generators of either ordered action on permutation functions. -/
noncomputable def orbitOperator (t : K) (x : Fin n → K) (rev : Bool) (i : Fin (n - 1)) :
    Module.End K (StandardWord n → K) :=
  orbitExchange t x (fromLetter rev i) (toLetter rev i)

/-- Both orientations satisfy the relations of the same Hecke algebra. -/
theorem orbitOperator_relations (t : K) {x : Fin n → K} (hx : Function.Injective x) (rev : Bool) :
    TypeAHecke.Relations n t (orbitOperator t x rev) := by
  refine ⟨fun i => orbitExchange_square t hx (fromLetter_ne rev i), ?_, ?_⟩
  · intro i j h
    have he : largeLetter i = smallLetter j := Fin.ext h
    have hl := smallLetter_lt i
    rw [he] at hl
    have hr := smallLetter_lt j
    have ha := hl.trans hr
    cases rev
    · simp only [orbitOperator, fromLetter, toLetter, Bool.false_eq_true, ↓reduceIte, he]
      exact orbitExchange_braid t hx hl.ne hr.ne ha.ne
    · simp only [orbitOperator, fromLetter, toLetter, ↓reduceIte, he]
      exact (orbitExchange_braid t hx hr.ne' hl.ne' ha.ne').symm
  · intro i j h
    have hl := smallLetter_lt i
    have hm : largeLetter i < smallLetter j := h
    have hr := smallLetter_lt j
    cases rev
    · exact orbitExchange_distant t x (hl.trans hm).ne ((hl.trans hm).trans hr).ne
        hm.ne (hm.trans hr).ne
    · exact orbitExchange_distant t x (hm.trans hr).ne hm.ne
        ((hl.trans hm).trans hr).ne (hl.trans hm).ne

/-- Specialization to the actual power labels of a French diagram. -/
noncomputable def fillingOperator (μ : Nat.Partition n) (rev : Bool) (i : Fin (n - 1)) :
    Module.End (ColorField n) (StandardWord n → ColorField n) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact orbitOperator (tau n) (readingValues μ) rev i

/-- Equations (33) and (34) together, as a quotient with a nonzero denominator. -/
theorem fillingOperator_apply (μ : Nat.Partition n) (rev : Bool) (i : Fin (n - 1))
    (f : StandardWord n → ColorField n) (T : StandardWord n) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    let x := coordinates μ T (fromLetter rev i)
    let y := coordinates μ T (toLetter rev i)
    y - x ≠ 0 ∧ fillingOperator μ rev i f T =
      ((tau n - 1) * y * f T + (y - tau n * x) *
        f (switchLetters (smallLetter i) (largeLetter i) T)) / (y - x) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have h := (coordinates_injective μ T).ne (fromLetter_ne rev i)
  refine ⟨sub_ne_zero.mpr h.symm, ?_⟩
  rw [← switch_ordered rev]
  exact exchange_eq (tau n) h _ _

/-- Generator relations on the original filling space. -/
theorem fillingOperator_relations (μ : Nat.Partition n) (rev : Bool) :
    TypeAHecke.Relations n (tau n) (fillingOperator μ rev) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have hx : Function.Injective (readingValues μ) :=
    (boxValue_injective μ).comp (reading μ).injective
  exact orbitOperator_relations (tau n) hx rev

/-- An algebra action on all functions with the specified generator images. -/
noncomputable def fillingAction (μ : Nat.Partition n) (rev : Bool) :
    TypeAHecke.Hecke n (tau n) →ₐ[ColorField n]
      Module.End (ColorField n) (StandardWord n → ColorField n) :=
  TypeAHecke.lift (fillingOperator_relations μ rev)

/-- The left module uses the prescribed pair operator at every simple generator. -/
theorem fillingAction_generator (μ : Nat.Partition n) (rev : Bool) (i : Fin (n - 1)) :
    fillingAction μ rev (TypeAHecke.generator n (tau n) i) = fillingOperator μ rev i :=
  TypeAHecke.lift_generator _ i

end LeanSF.QtKostka
