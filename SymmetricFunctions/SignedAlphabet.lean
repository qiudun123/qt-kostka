module

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Fintype.Prod

/-! The actual alphabet a-minus < a-plus with the separately defined, negative-reflexive comparison. -/

@[expose] public section

namespace LeanSF.SignedAlphabet

abbrev Letter (α : Type*) := α ×ₗ Bool

def negative {α : Type*} (a : α) : Letter α := toLex (a, false)
def positive {α : Type*} (a : α) : Letter α := toLex (a, true)
def value {α : Type*} (c : Letter α) : α := (ofLex c).1
def IsNegative {α : Type*} (c : Letter α) : Prop := (ofLex c).2 = false

@[instance_reducible] noncomputable def fintype (α : Type*) [Fintype α] : Fintype (Letter α) :=
  Fintype.ofEquiv (α × Bool) toLex

variable {α : Type*}

@[simp] theorem negative_value (a : α) : value (negative a) = a := rfl
@[simp] theorem positive_value (a : α) : value (positive a) = a := rfl

variable [LinearOrder α]

def Precedes (c d : Letter α) : Prop := value c < value d ∨ value c = value d ∧ IsNegative c

theorem precedes_iff_signed_order (c d : Letter α) :
    Precedes c d ↔ c < d ∨ c = d ∧ IsNegative c := by
  obtain ⟨⟨a, s⟩, rfl⟩ := toLex.surjective c
  obtain ⟨⟨b, t⟩, rfl⟩ := toLex.surjective d
  cases s <;> cases t <;> simp [Precedes, value, IsNegative, Prod.Lex.toLex_lt_toLex]

@[simp] theorem precedes_self_iff (c : Letter α) : Precedes c c ↔ IsNegative c := by
  simp only [Precedes, lt_self_iff_false, true_and, false_or]

@[simp] theorem precedes_negative_negative (a b : α) : Precedes (negative a) (negative b) ↔ a ≤ b := by
  simp [Precedes, negative, value, IsNegative, ← le_iff_lt_or_eq]

@[simp] theorem precedes_negative_positive (a b : α) : Precedes (negative a) (positive b) ↔ a ≤ b := by
  simp [Precedes, negative, positive, value, IsNegative, ← le_iff_lt_or_eq]

@[simp] theorem precedes_positive_negative (a b : α) : Precedes (positive a) (negative b) ↔ a < b := by
  simp [Precedes, negative, positive, value, IsNegative]

@[simp] theorem precedes_positive_positive (a b : α) : Precedes (positive a) (positive b) ↔ a < b := by
  simp [Precedes, positive, value, IsNegative]

theorem negative_lt_positive (a : α) : negative a < positive a := by
  rw [negative, positive, Prod.Lex.toLex_lt_toLex]
  refine Or.inr ⟨rfl, ?_⟩
  change false < true
  decide

theorem precedes_trans {a b c : Letter α} (hab : Precedes a b) (hbc : Precedes b c) : Precedes a c := by
  rcases hab with hab | ⟨hab, ha⟩
  · rcases hbc with hbc | ⟨hbc, _⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inl (hab.trans_le hbc.le)
  · rcases hbc with hbc | ⟨hbc, _⟩
    · exact Or.inl (hab.le.trans_lt hbc)
    · exact Or.inr ⟨hab.trans hbc, ha⟩

def positiveEmbedding : α ↪o Letter α where
  toFun := positive
  inj' := by
    intro a b h
    exact congrArg value h
  map_rel_iff' := by
    intro a b
    simp [positive, Prod.Lex.toLex_le_toLex, ← le_iff_lt_or_eq]

end LeanSF.SignedAlphabet
