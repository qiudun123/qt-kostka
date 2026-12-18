module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! The independent specification uses ordinary alphabets for all Schur and
power-sum tests. The operators act on the polynomial algebra in the elementary
generators. No filling enters the definition of a modified Kostka coefficient. -/

namespace QtKostka.Challenge
noncomputable section
open MvPolynomial

/-- Rational functions of two independent variables. -/
abbrev K := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The polynomial variable numbered zero is q. -/
def q : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0)

/-- The polynomial variable numbered one is t. -/
def t : K := algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1)

/-- The inclusion of polynomials with natural coefficients into the rational function field. -/
def includeNat : MvPolynomial (Fin 2) ℕ →+* K :=
  (algebraMap (MvPolynomial (Fin 2) ℚ) K).comp (MvPolynomial.map (Nat.castRingHom ℚ))

/-- In this algebra generator i denotes the elementary symmetric function of index i+1. -/
abbrev Sym := MvPolynomial ℕ K

/-- Evaluate in m ordinary letters, including the empty alphabet. -/
def letters (m : ℕ) : Sym →ₐ[K] MvPolynomial (Fin m) K :=
  aeval (fun i => esymm (Fin m) K (i+1))

/-- Test a positive power sum by its values on every alphabet. -/
def IsPower (r : ℕ+) (P : Sym) : Prop :=
  P.IsWeightedHomogeneous Nat.succ (r : ℕ) ∧
    ∀ m, letters m P = psum (Fin m) K r

/-- The plethystic substitution X ↦ X(1-z) acts diagonally on positive power sums. -/
def Scales (z : K) (A : Sym →ₐ[K] Sym) : Prop :=
  ∀ (r : ℕ+) (P : Sym), IsPower r P → A P = (1 - z ^ (r : ℕ)) • P

variable {n : ℕ}

/-- Jacobi-Trudi in m letters. A negative complete index gives zero. -/
def s (m : ℕ) (lam : Nat.Partition n) : MvPolynomial (Fin m) K :=
  Matrix.det (fun i j : Fin ((YoungDiagram.ofPartition lam).colLen 0) =>
    let d : ℤ := ((YoungDiagram.ofPartition lam).rowLen i : ℤ) - (i : ℕ) + (j : ℕ)
    if 0 ≤ d then hsymm (Fin m) K d.toNat else 0)

/-- A single Schur expansion valid for all finite alphabets. -/
def Expands (F : Sym) (c : Nat.Partition n → K) : Prop :=
  ∀ m, letters m F = ∑ lam, c lam • s m lam

/-- Every initial row sum for the left partition is bounded by the corresponding right sum. -/
def Below (μ ν : Nat.Partition n) : Prop :=
  ∀ r, (∑ i ∈ Finset.range r, (YoungDiagram.ofPartition μ).rowLen i) ≤
       (∑ i ∈ Finset.range r, (YoungDiagram.ofPartition ν).rowLen i)

/-- Schur support after a plethystic substitution. -/
def Flag (μ : Nat.Partition n) (z : K) (F : Sym) : Prop :=
  ∃ A c, Scales z A ∧ Expands (n := n) (A F) c ∧ ∀ ν, c ν ≠ 0 → Below μ ν

/-- The two dominance conditions, homogeneity and value at the alphabet {1}. -/
def IsModified (μ : Nat.Partition n) (F : Sym) : Prop :=
  F.IsWeightedHomogeneous Nat.succ n ∧
  Flag μ q F ∧ Flag μ.conjugate t F ∧
  aeval (fun _ : Fin 1 => (1 : K)) (letters 1 F) = 1

/-- The whole column of modified Kostka coefficients for μ. -/
def IsColumn (μ : Nat.Partition n) (c : Nat.Partition n → K) : Prop :=
  ∃ F, IsModified μ F ∧ Expands F c

end
end QtKostka.Challenge

namespace QtKostka.Challenge

section PartitionRows

def partitionLength {n : ℕ} (μ : Nat.Partition n) : ℕ :=
  (YoungDiagram.ofPartition μ).colLen 0

def partitionRow {n : ℕ} (μ : Nat.Partition n) (i : Fin (partitionLength μ)) : ℕ :=
  (YoungDiagram.ofPartition μ).rowLen i

theorem partitionRow_ofFn {n : ℕ} (μ : Nat.Partition n) :
    List.ofFn (partitionRow μ) = (YoungDiagram.ofPartition μ).rowLens := by
  apply List.ext_getElem
  · rw [List.length_ofFn, YoungDiagram.length_rowLens]
    rfl
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, YoungDiagram.get_rowLens, partitionRow]

theorem partitionRow_multiset {n : ℕ} (μ : Nat.Partition n) :
    (List.ofFn (partitionRow μ) : Multiset ℕ) = μ.parts := by
  rw [partitionRow_ofFn, YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]

theorem partitionRow_sum {n : ℕ} (μ : Nat.Partition n) : ∑ i, partitionRow μ i = n := by
  rw [← List.sum_ofFn, ← Multiset.sum_coe, partitionRow_multiset, μ.parts_sum]

end PartitionRows

section JacobiTrudiPadding

def partitionPaddedRow {n : ℕ} (μ : Nat.Partition n) (i : ℕ) : ℕ :=
  (YoungDiagram.ofPartition μ).rowLen i

theorem partitionPaddedRow_eq_zero {n : ℕ} (μ : Nat.Partition n) {i : ℕ}
    (hi : partitionLength μ ≤ i) : partitionPaddedRow μ i = 0 := by
  by_contra h
  have hp : 0 < partitionPaddedRow μ i := Nat.pos_of_ne_zero h
  have hm : (i, 0) ∈ YoungDiagram.ofPartition μ :=
    YoungDiagram.mem_iff_lt_rowLen.mpr hp
  have hl := YoungDiagram.mem_iff_lt_colLen.mp hm
  exact (Nat.not_lt_of_le hi) hl

end JacobiTrudiPadding

section Diagram

open YoungDiagram

variable {n : ℕ}

/-- The cells of the French diagram, with row as first coordinate. -/
abbrev Cell (μ : Nat.Partition n) := ↥(ofPartition μ).cells

/-- The number of cells in the diagram of a partition. -/
theorem card_cell (μ : Nat.Partition n) : Fintype.card (Cell μ) = n :=
  (Fintype.card_coe _).trans (card_ofPartition μ)

/-- Length of the bottom row. -/
def width (μ : Nat.Partition n) : ℕ := (ofPartition μ).rowLen 0

variable {μ : Nat.Partition n}

/-- Each column occurring in a cell lies inside the bottom row. -/
theorem col_lt_width (u : Cell μ) : u.val.2 < width μ := by
  apply mem_iff_lt_rowLen.mp
  exact (ofPartition μ).up_left_mem (Nat.zero_le _) le_rfl u.property

/-- Read the highest row first and each row from left to right. -/
def readingKey (u : Cell μ) : ℕᵒᵈ ×ₗ ℕ := toLex (OrderDual.toDual u.val.1, u.val.2)

/-- The reading key remembers the whole cell. -/
theorem readingKey_injective (μ : Nat.Partition n) :
    Function.Injective (readingKey (μ := μ)) := by
  intro u v h
  have e := toLex.injective h
  exact Subtype.ext (Prod.ext (OrderDual.toDual.injective (congrArg Prod.fst e))
    (congrArg Prod.snd e))

/-- The order used exclusively for reading cells. -/
noncomputable abbrev readingOrder (μ : Nat.Partition n) : LinearOrder (Cell μ) :=
  LinearOrder.lift' readingKey (readingKey_injective μ)

/-- The bijection from reading positions to the cells. -/
noncomputable def reading (μ : Nat.Partition n) : Fin n ≃ Cell μ := by
  let _ : LinearOrder (Cell μ) := readingOrder μ
  exact (Fintype.orderIsoFinOfCardEq (Cell μ) (card_cell μ)).toEquiv

/-- A cell one row below, provided that the original cell is off the bottom. -/
def below (u : Cell μ) (h : 0 < u.val.1) : Cell μ :=
  ⟨(u.val.1 - 1, u.val.2), (ofPartition μ).up_left_mem (Nat.sub_lt h Nat.one_pos).le
    le_rfl u.property⟩

/-- The cells counted up through a given cell, traversing the columns downwards
from the right. -/
def labelPrefix (u : Cell μ) : Finset (Cell μ) :=
  Finset.univ.filter fun v =>
    u.val.2 < v.val.2 ∨ u.val.2 = v.val.2 ∧ u.val.1 ≤ v.val.1

/-- The column label counts visited cells and the skipped integers between columns. -/
def boxLabel (u : Cell μ) : ℕ :=
  (labelPrefix u).card + (width μ - 1 - u.val.2)

end Diagram

section ColorField

/-- The number `h` of triples of colors. For the empty diagram we use
the same extension with three colors, without asserting minimality. -/
def colorBlock (n : ℕ) : ℕ := 3 ^ Nat.log 3 (2 * n)

/-- The color modulus `M = 3h`. -/
def colorModulus (n : ℕ) : ℕ := 3 ^ (Nat.log 3 (2 * n) + 1)

/-- The color set splits into three equal intervals. -/
theorem colorModulus_eq (n : ℕ) : colorModulus n = 3 * colorBlock n := by
  rw [colorModulus, pow_succ', colorBlock]

end ColorField

section ColorParity

/-- The block size is positive even at the empty extension. -/
theorem colorBlock_pos (n : ℕ) : 0 < colorBlock n :=
  pow_pos (by decide : 0 < 3) _

/-- The shift is smaller than one full circuit of the colors. -/
theorem colorBlock_lt (n : ℕ) : colorBlock n < colorModulus n := by
  rw [colorModulus_eq]
  exact lt_of_eq_of_lt (one_mul (colorBlock n)).symm
    (Nat.mul_lt_mul_of_pos_right (by decide : 1 < 3) (colorBlock_pos n))

/-- Representatives in the fixed order from zero to `M-1`. -/
abbrev Color (n : ℕ) := Fin (colorModulus n)

/-- The second color counted by a placement, with cyclic wraparound. -/
def shiftedColor {n : ℕ} (b : Color n) : Color n :=
  ⟨(b.val + colorBlock n) % colorModulus n, Nat.mod_lt _ ((colorBlock_pos n).trans
    (colorBlock_lt n))⟩

/-- A column contributes once for every placement hitting the given row.
The test is the inclusive disjunction of the two color conditions. -/
def incidenceCount {n : ℕ} (bs : List (Color n)) (c : Color n) : ℕ :=
  ∑ j : Fin bs.length, if c = bs.get j ∨ c = shiftedColor (bs.get j) then 1 else 0

end ColorParity

section PermutationSum

variable {n : ℕ}

/-- A reading word in which each of the labels occurs exactly once. -/
abbrev StandardWord (n : ℕ) := Equiv.Perm (Fin n)

end PermutationSum

section OrbitBasis

variable {n : ℕ} {K : Type*} [Field K] {x : Fin n → K}

/-- The original staircase of allowed powers. -/
abbrev ArtinExponent (n : ℕ) := (i : Fin n) → Fin (n - i.val)

end OrbitBasis

section Content

variable {n k : ℕ}

/-- A weak composition may have internal and trailing zero parts. -/
def IsWeakComposition (n : ℕ) (α : Fin k → ℕ) : Prop := ∑ a, α a = n

/-- The content condition counts every letter in the fixed alphabet. -/
def HasContent (α : Fin k → ℕ) (w : Fin n → Fin k) : Prop :=
  ∀ a, (Finset.univ.filter fun i => w i = a).card = α a

/-- The set of fillings of prescribed content, represented by reading words. -/
abbrev ContentWords (n : ℕ) (α : Fin k → ℕ) := {w : Fin n → Fin k // HasContent α w}

/-- The number of positions whose letters belong to any prescribed subset. -/
theorem count_letters {α : Fin k → ℕ} {w : Fin n → Fin k} (hw : HasContent α w)
    (s : Finset (Fin k)) :
    (Finset.univ.filter fun i => w i ∈ s).card = ∑ a ∈ s, α a := by
  unfold HasContent at hw
  simp only [← hw, Finset.card_filter]
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_ite_eq s (w i) (fun _ => 1)).symm

/-- The number of labels before the block of a letter. -/
def blockStart (α : Fin k → ℕ) (a : Fin k) : ℕ := ∑ b ∈ Finset.Iio a, α b

/-- The number of labels up to and including the given block. -/
def blockEnd (α : Fin k → ℕ) (a : Fin k) : ℕ := ∑ b ∈ Finset.Iic a, α b

/-- The two partial sums differ by the specified multiplicity. -/
theorem blockEnd_eq (α : Fin k → ℕ) (a : Fin k) :
    blockEnd α a = blockStart α a + α a := by
  have e : Finset.Iic a = insert a (Finset.Iio a) := by
    ext b
    rw [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
    exact le_iff_eq_or_lt
  have hn : a ∉ Finset.Iio a := fun h => lt_irrefl a (Finset.mem_Iio.mp h)
  rw [blockEnd, blockStart, e, Finset.sum_insert hn, add_comm]

/-- Equation (15) as a half-open interval inside the standard alphabet. -/
def labelBlock (n : ℕ) (α : Fin k → ℕ) (a : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun j => blockStart α a ≤ j.val ∧ j.val < blockEnd α a

/-- The label block contains exactly the specified integers. -/
theorem mem_labelBlock {α : Fin k → ℕ} {a : Fin k} {j : Fin n} :
    j ∈ labelBlock n α a ↔ blockStart α a ≤ j.val ∧ j.val < blockEnd α a := by
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Distinct blocks are ordered by their letters, regardless of empty intervening blocks. -/
theorem labelBlock_lt {α : Fin k → ℕ} {a b : Fin k} {u v : Fin n}
    (h : a < b) (hu : u ∈ labelBlock n α a) (hv : v ∈ labelBlock n α b) : u < v := by
  have hs : blockEnd α a ≤ blockStart α b := Finset.sum_le_sum_of_subset
    (fun _ hx => Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hx).trans_lt h))
  exact (mem_labelBlock.mp hu).2.trans_le (hs.trans (mem_labelBlock.mp hv).1)

/-- Even when the content has zeros, a label cannot belong to two different blocks. -/
theorem labelBlock_unique {α : Fin k → ℕ} {a b : Fin k} {u : Fin n}
    (ha : u ∈ labelBlock n α a) (hb : u ∈ labelBlock n α b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact (lt_irrefl u (labelBlock_lt h ha hb)).elim
  · exact h
  · exact (lt_irrefl u (labelBlock_lt h hb ha)).elim

/-- A refinement replaces the occurrences of each letter bijectively by its label block. -/
def IsRefinement (α : Fin k → ℕ) (w : Fin n → Fin k) (T : StandardWord n) : Prop :=
  ∀ a, Set.BijOn T {i | w i = a} ↑(labelBlock n α a)

/-- For a permutation it suffices to test membership at every position. -/
theorem refinement_iff_mem {α : Fin k → ℕ} {w : Fin n → Fin k} {T : StandardWord n} :
    IsRefinement α w T ↔ ∀ i, T i ∈ labelBlock n α (w i) := by
  constructor
  · exact fun h i => (h (w i)).mapsTo (show i ∈ {j | w j = w i} from rfl)
  · intro h a
    refine ⟨?_, T.injective.injOn, ?_⟩
    · intro i hi
      change w i = a at hi
      rw [← hi]
      exact h i
    · intro j hj
      refine ⟨T.symm j, ?_, T.apply_symm_apply j⟩
      have he := h (T.symm j)
      rw [T.apply_symm_apply] at he
      exact labelBlock_unique he hj

/-- The rank of a label is the number of strictly smaller labels in the permutation. -/
theorem count_smaller (T : StandardWord n) (i : Fin n) :
    (Finset.univ.filter fun j => T j < T i).card = (T i).val := by
  have e : Finset.Iio (T i) = Finset.univ.filter fun t => t < T i := by ext; simp
  rw [← Fin.card_Iio, e, Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp T (fun t => if t < T i then 1 else 0)

/-- The weak rank counts all labels up to the specified one. -/
theorem count_at_most (T : StandardWord n) (i : Fin n) :
    (Finset.univ.filter fun j => T j ≤ T i).card = (T i).val + 1 := by
  have e : Finset.Iic (T i) = Finset.univ.filter fun t => t ≤ T i := by ext; simp
  rw [← Fin.card_Iic, e, Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp T (fun t => if t ≤ T i then 1 else 0)

/-- Strict order between different letters forces the actual block bijections. -/
theorem refinement_of_order {α : Fin k → ℕ} {w : Fin n → Fin k} {T : StandardWord n}
    (hw : HasContent α w) (h : ∀ i j, w i < w j → T i < T j) : IsRefinement α w T := by
  rw [refinement_iff_mem]
  intro i
  rw [mem_labelBlock, blockStart, blockEnd, ← count_letters hw, ← count_letters hw]
  constructor
  · rw [← count_smaller T i]
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j i
      (Finset.mem_Iio.mp (Finset.mem_filter.mp hj).2)⟩
  · apply Nat.succ_le_iff.mp
    rw [Nat.succ_eq_add_one, ← count_at_most T i]
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Iic.mpr
      (le_of_not_gt fun he => (Finset.mem_filter.mp hj).2.not_gt (h i j he))⟩

end Content

section ExchangeFamily

variable {n : ℕ}

/-- The smaller letter in an adjacent pair. -/
def smallLetter (i : Fin (n - 1)) : Fin n := ⟨i.val, i.isLt.trans_le (Nat.sub_le _ _)⟩

/-- The larger letter in an adjacent pair. -/
def largeLetter (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, Nat.lt_sub_iff_add_lt.mp i.isLt⟩

end ExchangeFamily

section LabelBlocks

variable {n k : ℕ} {α : Fin k → ℕ}

/-- The endpoint of every block is at most the total size. -/
theorem blockEnd_le (hα : IsWeakComposition n α) (a : Fin k) : blockEnd α a ≤ n :=
  (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.Iic a)) (f := α)).trans_eq hα

/-- A block has exactly its prescribed multiplicity, including multiplicity zero. -/
theorem card_labelBlock (hα : IsWeakComposition n α) (a : Fin k) :
    (labelBlock n α a).card = α a := by
  have he : (labelBlock n α a).map Fin.valEmbedding =
      Finset.Ico (blockStart α a) (blockEnd α a) := by
    ext i
    rw [Finset.mem_map, Finset.mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact mem_labelBlock.mp hj
    · intro h
      exact ⟨⟨i, h.2.trans_le (blockEnd_le hα a)⟩, mem_labelBlock.mpr h, rfl⟩
  rw [← Finset.card_map (f := Fin.valEmbedding), he, Nat.card_Ico, blockEnd_eq,
    Nat.add_sub_cancel_left]

/-- The blocks partition the entire standard alphabet. -/
theorem labelBlocks_cover (hα : IsWeakComposition n α) :
    Finset.univ.biUnion (labelBlock n α) = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [Finset.card_biUnion, Fintype.card_fin]
  · simp only [card_labelBlock hα]
    exact hα
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun _ ha hb => hab (labelBlock_unique ha hb)

/-- Every standard label comes from some letter of the original word. -/
theorem exists_block_letter (hα : IsWeakComposition n α) (i : Fin n) :
    ∃ a, i ∈ labelBlock n α a := by
  have hi : i ∈ Finset.univ.biUnion (labelBlock n α) := by
    rw [labelBlocks_cover hα]
    exact Finset.mem_univ _
  obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hi
  exact ⟨a, ha⟩

/-- Reverse the replacement of letters by the labels in each block. -/
noncomputable def underlyingWord (hα : IsWeakComposition n α) (T : StandardWord n) :
    Fin n → Fin k := fun i => (exists_block_letter hα (T i)).choose

/-- The standard word is a refinement of its underlying word. -/
theorem underlyingWord_refines (hα : IsWeakComposition n α) (T : StandardWord n) :
    IsRefinement α (underlyingWord hα T) T :=
  refinement_iff_mem.mpr fun i => (exists_block_letter hα (T i)).choose_spec

/-- A refinement determines its word uniquely. -/
theorem IsRefinement.underlying_eq {w : Fin n → Fin k} {T : StandardWord n}
    (h : IsRefinement α w T) (hα : IsWeakComposition n α) : underlyingWord hα T = w := by
  funext i
  exact labelBlock_unique (refinement_iff_mem.mp (underlyingWord_refines hα T) i)
    (refinement_iff_mem.mp h i)

/-- The underlying word has exactly the prescribed content. -/
theorem underlyingWord_content (hα : IsWeakComposition n α) (T : StandardWord n) :
    HasContent α (underlyingWord hα T) := by
  intro a
  rw [← card_labelBlock hα a]
  apply Finset.card_bij (fun i _ => T i)
  · intro i hi
    have h := refinement_iff_mem.mp (underlyingWord_refines hα T) i
    rwa [(Finset.mem_filter.mp hi).2] at h
  · exact fun _ _ _ _ h => T.injective h
  · intro j hj
    obtain ⟨i, hi, he⟩ := (underlyingWord_refines hα T a).surjOn hj
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, he⟩

end LabelBlocks

section Attack

variable {n : ℕ}

/-- Row of a reading position, counted upwards from zero. -/
noncomputable def rowAt (μ : Nat.Partition n) (i : Fin n) : ℕ := (reading μ i).val.1

/-- Column of a reading position, counted from the left. -/
noncomputable def colAt (μ : Nat.Partition n) (i : Fin n) : ℕ := (reading μ i).val.2

/-- Reading positions outside the bottom row, the possible descents. -/
noncomputable def descentDomain (μ : Nat.Partition n) : Finset (Fin n) :=
  Finset.univ.filter fun i => 0 < rowAt μ i

/-- Position immediately below, fixing bottom positions. -/
noncomputable def lower (μ : Nat.Partition n) (i : Fin n) : Fin n :=
  if h : 0 < rowAt μ i then (reading μ).symm (below (reading μ i) h) else i

/-- The cutoff r of the paper with the bottom sentinel n in zero-based indexing. -/
noncomputable def cutoff (μ : Nat.Partition n) (i : Fin n) : ℕ :=
  if i ∈ descentDomain μ then (lower μ i).val else n

/-- Boxes to the right in the same row. -/
def RightOf (μ : Nat.Partition n) (i j : Fin n) : Prop :=
  rowAt μ i = rowAt μ j ∧ colAt μ i < colAt μ j

/-- Geometric attacking pairs, horizontal or oblique. -/
def Attacks (μ : Nat.Partition n) (i j : Fin n) : Prop :=
  RightOf μ i j ∨ rowAt μ i = rowAt μ j + 1 ∧ colAt μ j < colAt μ i

end Attack

section Inversion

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

variable {μ : Nat.Partition n} {w : Fin n → A}

/-- The inversion statistic with the descent-arm correction. -/
noncomputable def inversion (μ : Nat.Partition n) (w : Fin n → A) : ℕ :=
  inversionCount μ w - ∑ i ∈ descents μ w, arm μ i

/-- Degree with a tail of length n minus the zero-based cutoff at each descent. -/
noncomputable def fillingDegree (μ : Nat.Partition n) (w : Fin n → A) : ℕ :=
  inversionCount μ w + ∑ i ∈ descents μ w, (n - cutoff μ i)

/-- The shift from the inversion statistic to degree for a prescribed descent set. -/
noncomputable def degreeShift (μ : Nat.Partition n) (D : Finset (Fin n)) : ℕ :=
  ∑ i ∈ D, (n - cutoff μ i + arm μ i)

/-- The major index prescribed by a descent set. -/
noncomputable def majorShift (μ : Nat.Partition n) (D : Finset (Fin n)) : ℕ :=
  ∑ i ∈ D, (leg μ i + 1)

end Inversion

section PairCount

open scoped Classical

variable {n : ℕ} {A : Type*} [LinearOrder A]

/-- The ordered pairs of positions i strictly before j. -/
def positionPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p => p.1 < p.2

end PairCount

section Standardization

variable {n k : ℕ} {α : Fin k → ℕ} {w : Fin n → Fin k}

/-- The letter and a tie key specifying an order on the occurrences. -/
def occurrenceKey (w : Fin n → Fin k) (t : StandardWord n) (i : Fin n) : Fin k ×ₗ Fin n :=
  toLex (w i, t i)

/-- The tie key is a permutation, so no two keys coincide. -/
theorem occurrenceKey_injective (w : Fin n → Fin k) (t : StandardWord n) :
    Function.Injective (occurrenceKey w t) := by
  intro i j h
  exact t.injective (congrArg Prod.snd (toLex.injective h))

/-- Order the occurrences first by letter, then by the chosen tie key. -/
noncomputable abbrev occurrenceOrder (w : Fin n → Fin k) (t : StandardWord n) :
    LinearOrder (Fin n) :=
  LinearOrder.lift' (occurrenceKey w t) (occurrenceKey_injective w t)

/-- Reading positions are sent to the ranks of their occurrences. -/
noncomputable def labelOccurrences (w : Fin n → Fin k) (t : StandardWord n) : StandardWord n :=
  (@Fintype.orderIsoFinOfCardEq (Fin n) (occurrenceOrder w t) _ n
    (Fintype.card_fin n)).toEquiv.symm

/-- Pairwise comparison of the actual ranks, including ties. -/
theorem labelOccurrences_lt (w : Fin n → Fin k) (t : StandardWord n) (i j : Fin n) :
    labelOccurrences w t i < labelOccurrences w t j ↔
      w i < w j ∨ w i = w j ∧ t i < t j := by
  let e := @Fintype.orderIsoFinOfCardEq (Fin n) (occurrenceOrder w t) _ n (Fintype.card_fin n)
  have he : labelOccurrences w t i < labelOccurrences w t j ↔
      occurrenceKey w t i < occurrenceKey w t j :=
    @OrderIso.lt_iff_lt (Fin n) (Fin n) (occurrenceOrder w t).toPartialOrder.toPreorder
      _ (RelIso.symm e) i j
  exact he.trans Prod.Lex.toLex_lt_toLex

/-- Every tie order gives a genuine refinement. -/
theorem labelOccurrences_refines (hw : HasContent α w) (t : StandardWord n) :
    IsRefinement α w (labelOccurrences w t) :=
  refinement_of_order hw fun i j h => (labelOccurrences_lt w t i j).mpr (.inl h)

/-- The standardized word, with occurrences of each letter labeled from left to right. -/
noncomputable def standardize (w : Fin n → Fin k) : StandardWord n :=
  labelOccurrences w (Equiv.refl _)

/-- The increasing refinement uses every prescribed label once. -/
theorem standardize_refines (hw : HasContent α w) : IsRefinement α w (standardize w) :=
  labelOccurrences_refines hw _

end Standardization

section DescentOrder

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

/-- The last label's position first, then the next-to-last, and so on. -/
def positionKey (T : StandardWord n) : Lex (Fin n → Fin n) :=
  toLex (fun i => T.symm i.rev)

/-- The key implements the total order of Definition 3.5. -/
noncomputable def fillingKey (μ : Nat.Partition n) (T : StandardWord n) :
    Lex (Fin n → ℕ) ×ₗ (Lex (Fin n → Fin n))ᵒᵈ :=
  toLex (descentKey (descents μ T), OrderDual.toDual (positionKey T))

end DescentOrder

section FirstRefinement

variable {n k : ℕ} {α : Fin k → ℕ} {w : Fin n → Fin k} {T : StandardWord n}

/-- Words of the specified content and descent set. -/
abbrev ContentFiber (μ : Nat.Partition n) (α : Fin k → ℕ) (D : Finset (Fin n)) :=
  {v : ContentWords n α // descents μ v.val = D}

end FirstRefinement

section Admissible

variable {n k : ℕ} {α : Fin k → ℕ} {e : Fin n → ℕ} {a : Fin k} {i j : Fin n}

/-- Weak increase along each label block, together with its upper bound. -/
def IsAdmissible (α : Fin k → ℕ) (e : Fin n → ℕ) : Prop :=
  ∀ a, MonotoneOn e (↑(labelBlock n α a) : Set (Fin n)) ∧
    ∀ i ∈ labelBlock n α a, e i ≤ n - blockEnd α a

/-- Ordinary integer entries of a finite Artin exponent. -/
def artinPowers (e : ArtinExponent n) (i : Fin n) : ℕ := (e i).val

/-- Definition 2.4 in finite coordinates. -/
abbrev Admissible (n : ℕ) (α : Fin k → ℕ) :=
  {e : ArtinExponent n // IsAdmissible α (artinPowers e)}

/-- Total degree of an ordinary exponent vector. -/
def exponentSum (e : Fin n → ℕ) : ℕ := ∑ i, e i

/-- Weight of an admissible exponent. -/
def admissibleWeight (e : Admissible n α) : ℕ := exponentSum (artinPowers e.val)

end Admissible

section CodeBijection

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- Ordinary inversions in a reading word, with no restriction to attacking pairs. -/
def ordinaryInversions {A : Type*} [LinearOrder A] (w : Fin n → A) : ℕ :=
  ((positionPairs n).filter fun p => w p.2 < w p.1).card

end CodeBijection

section AdjacentSort

variable {n k : ℕ} {w : Fin n → Fin k} {i : Fin (n-1)}

/-- The adjacent position permutation at index i. -/
def positionSwap (i : Fin (n-1)) : StandardWord n :=
  Equiv.swap (smallLetter i) (largeLetter i)

/-- The word after interchanging its two neighboring entries. -/
def swapAdjacentPositions (i : Fin (n-1)) (w : Fin n → Fin k) : Fin n → Fin k :=
  w ∘ positionSwap i

end AdjacentSort

section LeftmostSort

variable {n k : ℕ} {w : Fin n → Fin k} {i : Fin (n-1)}

/-- All currently available adjacent strict inversions. -/
def adjacentFalls (w : Fin n → Fin k) : Finset (Fin (n-1)) :=
  Finset.univ.filter fun i => w (largeLetter i) < w (smallLetter i)

/-- The index recorded in the next step when an exchange is possible. -/
def nextFall (h : (adjacentFalls w).Nonempty) : Fin (n-1) :=
  (adjacentFalls w).min' h

/-- Record the successive leftmost exchanges, up to the given number of steps. -/
def leftmostStepsAux : ℕ → (Fin n → Fin k) → List (Fin (n-1))
  | 0, _ => []
  | m+1, w => if h : (adjacentFalls w).Nonempty then
      nextFall h :: leftmostStepsAux m (swapAdjacentPositions (nextFall h) w)
    else []

/-- The actual list of exchanges in Step 2. -/
def leftmostSteps (w : Fin n → Fin k) : List (Fin (n-1)) :=
  leftmostStepsAux (ordinaryInversions w) w

end LeftmostSort

section PartitionBlocks

open YoungDiagram

variable {n : ℕ} {lam : Nat.Partition n}

/-- The actual row sequence is a weak composition of the required size. -/
theorem rows_total (lam : Nat.Partition n) : IsWeakComposition n (partitionRow lam) :=
  partitionRow_sum lam

/-- Length of the conjugate partition equals the number of columns. -/
theorem conjugate_length (lam : Nat.Partition n) :
    partitionLength lam.conjugate = width lam := by
  simp only [partitionLength, Nat.Partition.conjugate, ofPartition_toPartition,
    colLen_transpose, width]

/-- The row containing the given cell. -/
def cellRow (u : Cell lam) : Fin (partitionLength lam) :=
  ⟨u.val.1, mem_iff_lt_colLen.mp
    ((ofPartition lam).up_left_mem le_rfl (Nat.zero_le _) u.property)⟩

/-- The column containing the same cell, indexed by a row of the conjugate. -/
def cellColumn (u : Cell lam) : Fin (partitionLength lam.conjugate) :=
  ⟨u.val.2, (col_lt_width u).trans_eq (conjugate_length lam).symm⟩

/-- The column index within a row fits its length. -/
theorem column_lt_rowLength (u : Cell lam) :
    (cellColumn u).val < partitionRow lam (cellRow u) :=
  mem_iff_lt_rowLen.mp u.property

/-- The row and column of a cell uniquely determine it. -/
theorem cell_ext {u v : Cell lam} (hr : cellRow u = cellRow v) (hc : cellColumn u = cellColumn v) :
    u = v := Subtype.ext (Prod.ext (congrArg Fin.val hr) (congrArg Fin.val hc))

/-- The standard label at a specified offset of any given block. -/
def blockIndex {k : ℕ} {α : Fin k → ℕ} (hα : IsWeakComposition n α)
    (a : Fin k) (j : ℕ) (hj : j < α a) : Fin n :=
  ⟨blockStart α a + j, (Nat.add_lt_add_left hj _).trans_le
    ((blockEnd_eq α a).symm.trans_le (blockEnd_le hα a))⟩

/-- The offset construction stays in its block. -/
theorem blockIndex_mem {k : ℕ} {α : Fin k → ℕ} (hα : IsWeakComposition n α)
    (a : Fin k) (j : ℕ) (hj : j < α a) : blockIndex hα a j hj ∈ labelBlock n α a := by
  rw [mem_labelBlock, blockEnd_eq]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩

end PartitionBlocks

section DiagramPositions

variable {n : ℕ} {lam : Nat.Partition n}

/-- The label of a cell when rows are read successively. -/
def rowIndex (u : Cell lam) : Fin n :=
  blockIndex (rows_total lam) (cellRow u) (cellColumn u).val (column_lt_rowLength u)

/-- Formula for the position in the row word. -/
theorem rowIndex_val (u : Cell lam) :
    (rowIndex u).val = blockStart (partitionRow lam) (cellRow u) + u.val.2 := rfl

/-- Membership in the designated row interval. -/
theorem rowIndex_mem (u : Cell lam) :
    rowIndex u ∈ labelBlock n (partitionRow lam) (cellRow u) :=
  blockIndex_mem _ _ _ _

/-- Row offsets determine their original cell uniquely. -/
theorem rowIndex_injective (lam : Nat.Partition n) :
    Function.Injective (rowIndex (lam := lam)) := by
  intro u v h
  have hu := rowIndex_mem u
  rw [h] at hu
  have he := labelBlock_unique hu (rowIndex_mem v)
  apply cell_ext he
  have hh := congrArg Fin.val h
  rw [rowIndex_val, rowIndex_val, he] at hh
  exact Fin.ext (Nat.add_left_cancel hh)

/-- The row positions enumerate every cell. -/
noncomputable def rowPositions (lam : Nat.Partition n) : Cell lam ≃ Fin n :=
  Equiv.ofBijective rowIndex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rowIndex_injective lam, (card_cell lam).trans (Fintype.card_fin _).symm⟩)

end DiagramPositions

section DiagramWords

variable {n : ℕ} {lam : Nat.Partition n}

/-- For a position in a row block, return its column. This is ρ in Step 2. -/
noncomputable def sortingWord (lam : Nat.Partition n) :
    Fin n → Fin (partitionLength lam.conjugate) :=
  fun i => cellColumn ((rowPositions lam).symm i)

/-- Counting from an actual refinement works for any weak composition. -/
theorem IsRefinement.content {k : ℕ} {α : Fin k → ℕ} {w : Fin n → Fin k} {T : StandardWord n}
    (h : IsRefinement α w T) (hα : IsWeakComposition n α) : HasContent α w := by
  rw [← h.underlying_eq hα]
  exact underlyingWord_content _ _

end DiagramWords

section Rearrangements

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ} {σ ρ : StandardWord n} {e f g : Fin n → ℕ}

/-- A permutation of the labels respecting every block. -/
def BlockPerm (α : Fin k → ℕ) (σ : StandardWord n) : Prop :=
  ∀ a i, i ∈ labelBlock n α a ↔ σ i ∈ labelBlock n α a

/-- Rearrangement within each block as used in (47). -/
def Rearranges (α : Fin k → ℕ) (e f : Fin n → ℕ) : Prop :=
  ∃ σ : StandardWord n, BlockPerm α σ ∧ ∀ i, f i = e (σ i)

/-- The actual set of distinct exponents in formula (47). -/
noncomputable def rearrangements (e : Admissible n α) : Finset (ArtinExponent n) :=
  Finset.univ.filter fun u => Rearranges α (artinPowers e.val) (artinPowers u)

end Rearrangements

section InvariantDimension

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ}

/-- The word statistic used to take differences of the two consecutive cutoffs. -/
noncomputable def exactContent (μ : Nat.Partition n) (d : ℕ) (D : Finset (Fin n))
    (α : Fin k → ℕ) : Finset (ContentFiber μ α D) :=
  Finset.univ.filter fun w => fillingDegree μ w.val.val = d

end InvariantDimension

section PartitionSorting

open scoped Classical

variable {n : ℕ}

/-- Successive left indices recorded while sorting ρ. -/
noncomputable def sortingSteps (lam : Nat.Partition n) : List (Fin (n-1)) :=
  leftmostSteps (sortingWord lam)

end PartitionSorting

section SingleBlocks

variable {n : ℕ}

/-- The content (1ⁿ), also for n zero. -/
def onesContent (n : ℕ) : Fin n → ℕ := fun _ => 1

/-- This content has total size n. -/
theorem onesContent_total (n : ℕ) : IsWeakComposition n (onesContent n) := by
  simp [IsWeakComposition, onesContent]

/-- Each of its blocks contains precisely its own letter. -/
theorem mem_onesBlock (i j : Fin n) : i ∈ labelBlock n (onesContent n) j ↔ i = j := by
  rw [mem_labelBlock, blockEnd_eq, blockStart]
  unfold onesContent
  rw [Finset.sum_const,
    smul_eq_mul, mul_one, Fin.card_Iio]
  exact ⟨fun h => Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h.2) h.1),
    fun h => h ▸ ⟨le_rfl, Nat.lt_succ_self _⟩⟩

/-- A standard word gives a filling of content (1ⁿ) with only itself as a refinement. -/
theorem refines_ones_iff (w : Fin n → Fin n) (T : StandardWord n) :
    IsRefinement (onesContent n) w T ↔ ⇑T = w := by
  rw [refinement_iff_mem]
  exact ⟨fun h => funext fun i => (mem_onesBlock _ _).mp (h i),
    fun h i => (mem_onesBlock _ _).mpr (congrFun h i)⟩

/-- All standard words have singleton content. -/
theorem hasContent_ones (T : StandardWord n) : HasContent (onesContent n) T :=
  ((refines_ones_iff _ _).mpr rfl).content (onesContent_total n)

/-- Standard words identify with the L words without losing any fillings. -/
noncomputable def standardOnesEquiv (n : ℕ) : StandardWord n ≃ ContentWords n (onesContent n) where
  toFun T := ⟨T, hasContent_ones T⟩
  invFun w := standardize w.val
  left_inv T := Equiv.ext fun i =>
    congrFun ((refines_ones_iff _ _).mp (standardize_refines (hasContent_ones T))) i
  right_inv w := Subtype.ext ((refines_ones_iff _ _).mp (standardize_refines w.property))

end SingleBlocks

section TableauWords

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- Strict increase left to right within each row of a standard filling. -/
def TableauRows (lam : Nat.Partition n) (T : StandardWord n) : Prop :=
  ∀ ⦃i j⦄, rowAt lam i = rowAt lam j → colAt lam i < colAt lam j → T i < T j

/-- Strict increase upwards in each column. -/
def TableauColumns (lam : Nat.Partition n) (w : Fin n → Fin k) : Prop :=
  ∀ ⦃i j⦄, rowAt lam i < rowAt lam j → colAt lam i = colAt lam j → w i < w j

/-- A standard Young tableau viewed as a permutation in reading order. -/
def TableauStandard (lam : Nat.Partition n) (T : StandardWord n) : Prop :=
  TableauRows lam T ∧ TableauColumns lam T

/-- A semistandard filling has weak rows and strict columns. -/
def SemistandardWord (lam : Nat.Partition n) (w : Fin n → Fin k) : Prop :=
  (∀ ⦃i j⦄, rowAt lam i = rowAt lam j → colAt lam i < colAt lam j → w i ≤ w j) ∧
    TableauColumns lam w

/-- The finite indexing set of tableaux of a fixed shape and prescribed content. -/
abbrev SSYT (lam : Nat.Partition n) (α : Fin k → ℕ) :=
  {w : ContentWords n α // SemistandardWord lam w.val}

/-- Standard tableaux of a fixed partition, with each label used exactly once. -/
abbrev SYT (lam : Nat.Partition n) := {T : StandardWord n // TableauStandard lam T}

/-- The ordinary Kostka number as a count. -/
noncomputable def kostkaCount (lam : Nat.Partition n) (α : Fin k → ℕ) : ℕ :=
  Fintype.card (SSYT lam α)

end TableauWords

section Placements

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ} {w : ContentWords n α} {T : StandardWord n}

/-- All refinements without a prescribed descent set. -/
noncomputable def allRefinements (w : ContentWords n α) : Finset (StandardWord n) :=
  Finset.univ.filter fun T => IsRefinement α w.val T

/-- Assign the entries in any order to the corresponding occurrences. -/
noncomputable def placements (w : ContentWords n α) (e : Fin n → ℕ) :
    Finset (Fin n → ℕ) :=
  (allRefinements w).image fun T : StandardWord n => e ∘ T

/-- The retention test after Step 3. -/
def BlockDistinct (α : Fin k → ℕ) (e : Fin n → ℕ) : Prop :=
  ∀ a, Set.InjOn e (↑(labelBlock n α a) : Set (Fin n))

end Placements

section PlacementColors

variable {n k : ℕ} {α : Fin k → ℕ}

/-- Choose the standard representative of a nonnegative integer. -/
def colorOf (n a : ℕ) : Color n :=
  ⟨a % colorModulus n, Nat.mod_lt _ ((colorBlock_pos n).trans (colorBlock_lt n))⟩

/-- The initial color used in the oddness test. -/
def zeroColor (n : ℕ) : Color n :=
  ⟨0, (colorBlock_pos n).trans (colorBlock_lt n)⟩

/-- Increment of color in the exchange procedure. -/
def nextColor (z : Color n) : Color n := colorOf n (z.val + 1)

/-- The residue b of a placement on the boxes of μ. -/
noncomputable def placementColor (μ : Nat.Partition n) (z : Color n)
    (p : Fin n → ℕ) : Color n :=
  colorOf n (z.val + ∑ i, boxLabel (reading μ i) * p i)

/-- All placement residues with repeats retained, even for equal colors. -/
noncomputable def placementResidues (μ : Nat.Partition n) (w : ContentWords n α)
    (e : Fin n → ℕ) (z : Color n) : List (Color n) :=
  (placements w e).toList.map (placementColor μ z)

end PlacementColors

section PlacementCancellation

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ} {a : Fin k} {i j : Fin n}

/-- A pair of a sequence and a color, with no upper bound on its entries. -/
abbrev ColoredTerm (n : ℕ) := (Fin n → ℕ) × Color n

/-- Discard a term if entries repeat within a block. Otherwise place it in all ways. -/
noncomputable def outputResidues (μ : Nat.Partition n) (w : ContentWords n α)
    (p : ColoredTerm n) : List (Color n) :=
  if BlockDistinct α p.1 then placementResidues μ w p.1 p.2 else []

end PlacementCancellation

namespace FiniteWordAdjacency

section FiniteWordAdjacency

variable {n : ℕ}

def left (i : Fin (n - 1)) : Fin n := ⟨i.val, i.isLt.trans_le (Nat.sub_le _ _)⟩

def right (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, Nat.lt_sub_iff_add_lt.mp i.isLt⟩

end FiniteWordAdjacency

end FiniteWordAdjacency

section RefinedPolynomial

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- The indexing set in Definition 2.11 on a finite alphabet. -/
noncomputable def refinedWords (μ : Nat.Partition n) (D : Finset (Fin n)) (d k : ℕ) :
    Finset (Fin n → Fin k) :=
  Finset.univ.filter fun w => descents μ w = D ∧ fillingDegree μ w = d

/-- Definition 2.11. Products are over the cells in the reading order. -/
noncomputable def refinedPolynomial (R : Type*) [CommRing R]
    (μ : Nat.Partition n) (D : Finset (Fin n)) (d k : ℕ) : MvPolynomial (Fin k) R :=
  ∑ w ∈ refinedWords μ D d k, ∏ i, MvPolynomial.X (w i)

end RefinedPolynomial

section IncidenceRows

variable {n k : ℕ} {α : Fin k → ℕ} {lam : Nat.Partition n}

/-- Words on the output lines of the table. -/
abbrev OutputWord (lam : Nat.Partition n) := ContentWords n (partitionRow lam)

/-- Words on the U lines of the table. -/
abbrev UpperWord (lam : Nat.Partition n) := ContentWords n (partitionRow lam.conjugate)

/-- A type and a filling, before specifying a row color. -/
abbrev TableLine (lam : Nat.Partition n) :=
  OutputWord lam ⊕ (StandardWord n ⊕ UpperWord lam)

/-- A row in Definition 2.1. -/
abbrev TableRow (lam : Nat.Partition n) := TableLine lam × Color n

/-- The associated set for each line, with strict descents only on O lines. -/
noncomputable def lineSet (μ : Nat.Partition n) : TableLine lam → Finset (Fin n)
  | .inl w => descents μ w.val
  | .inr (.inl T) => weakDescents μ T
  | .inr (.inr y) => weakDescents μ y.val

/-- Type and position tuple, with O preceding L and U in a tie. -/
noncomputable def lineKey : TableLine lam → ℕ ×ₗ Lex (Fin n → Fin n)
  | .inl w => toLex (0, positionKey (standardize w.val))
  | .inr (.inl T) => toLex (1, positionKey T)
  | .inr (.inr y) => toLex (2, positionKey (standardize y.val))

/-- Decreasing associated set, then type and tuple, then increasing color. -/
noncomputable def tableRowKey (μ : Nat.Partition n) (r : TableRow lam) :
    (Lex (Fin n → ℕ))ᵒᵈ ×ₗ ((ℕ ×ₗ Lex (Fin n → Fin n)) ×ₗ Color n) :=
  toLex (OrderDual.toDual (descentKey (lineSet μ r.1)), toLex (lineKey r.1, r.2))

/-- Strict precedence in Definition 2.3. -/
def RowBefore (μ : Nat.Partition n) (r s : TableRow lam) : Prop :=
  tableRowKey μ r < tableRowKey μ s

end IncidenceRows

section ColoredExchange

variable {n : ℕ}

/-- The exact half-open integer interval in the second branch of Step 3. -/
def exchangeInterval (i : Fin (n-1)) (e : Fin n → ℕ) : Finset ℕ :=
  Finset.Ioc (min (e (smallLetter i)) (e (largeLetter i)))
    (max (e (smallLetter i)) (e (largeLetter i)))

/-- Replace the two adjacent exponents by j and the complementary exponent. -/
def exchangeExponent (i : Fin (n-1)) (e : Fin n → ℕ) (j : ℕ) (a : Fin n) : ℕ :=
  if a = smallLetter i then j else
  if a = largeLetter i then e (smallLetter i) + e (largeLetter i) - j else e a

/-- Both color choices of the second branch for one allowed integer. -/
def exchangeChoices (i : Fin (n-1)) (p : ColoredTerm n) (j : ℕ) : List (ColoredTerm n) :=
  [(exchangeExponent i p.1 j, p.2), (exchangeExponent i p.1 j, nextColor p.2)]

/-- The complete list of replacements of a single colored pair. -/
noncomputable def exchangeOutputs (i : Fin (n-1)) (p : ColoredTerm n) : List (ColoredTerm n) :=
  (p.1 ∘ positionSwap i, nextColor p.2) ::
    (exchangeInterval i p.1).toList.flatMap (exchangeChoices i p)

end ColoredExchange

section IncidenceSteps

variable {n k : ℕ} {α : Fin k → ℕ}

/-- Step 1, starting from the distinct rearrangements within the indicated blocks. -/
noncomputable def initialTerms (e : Admissible n α) (z : Color n) : List (ColoredTerm n) :=
  (rearrangements e).toList.map fun u => (artinPowers u, z)

/-- Step 3 applied to every pair, starting with the last recorded position. -/
noncomputable def exchangePass : List (Fin (n-1)) → List (ColoredTerm n) → List (ColoredTerm n)
  | [], ps => ps
  | i :: r, ps => (exchangePass r ps).flatMap (exchangeOutputs i)

/-- The full multiset for a U column before the discard test. -/
noncomputable def upperTerms (lam : Nat.Partition n)
    (e : Admissible n (partitionRow lam.conjugate)) (z : Color n) : List (ColoredTerm n) :=
  exchangePass (sortingSteps lam) (initialTerms e z)

end IncidenceSteps

section IncidenceColumns

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ} {lam : Nat.Partition n} {s : ℤ}

/-- Both kinds of uncolored column indices in Definition 2.6. -/
abbrev ColumnIndex (lam : Nat.Partition n) :=
  Admissible n (onesContent n) ⊕ Admissible n (partitionRow lam.conjugate)

/-- The full type, exponent and color of one column. -/
abbrev TableColumn (lam : Nat.Partition n) := ColumnIndex lam × Color n

/-- Costs of L and U, independent of the coloring. -/
def indexCost : ColumnIndex lam → ℕ
  | .inl e => 1 + admissibleWeight e
  | .inr e => admissibleWeight e

/-- Cost of a column, including its type and its color. -/
def columnCost (C : TableColumn lam) : ℕ := indexCost C.1

/-- The multiset used for O rows, including the one-term L rule. -/
noncomputable def columnTerms : TableColumn lam → List (ColoredTerm n)
  | (.inl e, z) => [(artinPowers e.val, z)]
  | (.inr e, z) => upperTerms lam e z

end IncidenceColumns

section IncidenceTable

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- All placements for each line and column, recorded by color before the second hit. -/
noncomputable def tableResidues (μ : Nat.Partition n) :
    TableLine lam → TableColumn lam → List (Color n)
  | .inl w, C => (columnTerms C).flatMap (outputResidues μ w)
  | .inr (.inl T), (.inl e, z) =>
      placementResidues μ (standardOnesEquiv n T) (artinPowers e.val) z
  | .inr (.inl _), (.inr _, _) => []
  | .inr (.inr _), (.inl _, _) => []
  | .inr (.inr y), (.inr e, z) => placementResidues μ y (artinPowers e.val) z

/-- The nonnegative integer matrix in Section 2, including both cyclic color hits. -/
noncomputable def incidence (lam μ : Nat.Partition n) :
    Matrix (TableRow lam) (TableColumn lam) ℕ :=
  Matrix.of fun r C => incidenceCount (tableResidues μ r.1 C) r.2

/-- The reduction modulo two of one selected row sum. -/
noncomputable def rowBit (μ : Nat.Partition n) (S : Finset (TableColumn lam))
    (r : TableRow lam) : ZMod 2 :=
  ((∑ C ∈ S, incidence lam μ r C : ℕ) : ZMod 2)

/-- The selected columns give the parity required up to the target row. -/
def HasOddPattern (μ : Nat.Partition n) (w : OutputWord lam)
    (S : Finset (TableColumn lam)) : Prop :=
  (∀ r : TableRow lam, RowBefore μ r (.inl w,zeroColor n) → rowBit μ S r = 0) ∧
    rowBit μ S (.inl w,zeroColor n) = 1

/-- Definition 2.9 in the original order with the complementary degree budget. -/
def OddFilling (μ : Nat.Partition n) (w : OutputWord lam) : Prop :=
  ∃ S : Finset (TableColumn lam),
    (∀ C ∈ S, columnCost C ≤ n.choose 2 - fillingDegree μ w.val) ∧ HasOddPattern μ w S

end IncidenceTable

section OddRank

open scoped Classical

variable {n d : ℕ} {s : ℤ} {lam μ : Nat.Partition n} {D : Finset (Fin n)}

/-- Odd fillings of one degree and descent set with the prescribed content. -/
noncomputable def exactOdd (lam μ : Nat.Partition n) (d : ℕ) (D : Finset (Fin n)) :
    Finset (ContentFiber μ (partitionRow lam) D) :=
  (exactContent μ d D (partitionRow lam)).filter fun w => OddFilling (lam := lam) μ w.val

end OddRank

section Cocharge

open FiniteWordAdjacency

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ}

/-- Descents on a tableau, indexed by the smaller label in zero-based notation. -/
noncomputable def tableauDes (x : SYT lam) : Finset (Fin (n-1)) :=
  Finset.univ.filter fun i =>
    rowAt lam (x.val.symm (left i)) < rowAt lam (x.val.symm (right i))

/-- Total of the forced increments in the cut sequence expansion for (93). -/
def descentWeight (A : Finset (Fin (n-1))) : ℕ := ∑ i ∈ A, (n - (i.val+1))

/-- The manuscript convention for the cocharge of a standard tableau. -/
noncomputable def cocharge (x : SYT lam) : ℕ := descentWeight (n := n) (tableauDes x)

end Cocharge

section OddLevels

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ}

/-- The entire original set of odd words, before fixing degree or descent set. -/
noncomputable def oddWords (lam μ : Nat.Partition n) : Finset (OutputWord lam) :=
  Finset.univ.filter (OddFilling (lam := lam) μ)

end OddLevels

section PartitionLex

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ}

/-- The lexicographic comparison on padded row lengths. -/
def shapeKey (lam : Nat.Partition n) : Lex (Fin n → ℕ) :=
  toLex (fun i => partitionPaddedRow lam i)

/-- All earlier shapes in the decreasing order in Definition 1.6. -/
noncomputable def earlierShapes (lam : Nat.Partition n) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun ν => shapeKey lam < shapeKey ν

/-- An earlier shape has fewer predecessors. -/
theorem earlierShapes_lt (h : μ ∈ earlierShapes lam) :
    (earlierShapes μ).card < (earlierShapes lam).card := by
  apply Finset.card_lt_card
  refine ⟨?_,fun hs => (lt_irrefl (shapeKey μ)) (Finset.mem_filter.mp (hs h)).2⟩
  intro ν hν
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ((Finset.mem_filter.mp h).2).trans (Finset.mem_filter.mp hν).2⟩

end PartitionLex

section DescentInventory

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ}

/-- One descent set for each word of the required degree, before deletion. -/
noncomputable def descentInput (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    Multiset (Finset (Fin n)) :=
  (Finset.univ.filter (fun w : OutputWord lam => fillingDegree μ w.val = d)).val.map
    (fun w => descents μ w.val)

/-- Definition 1.6. The smaller recursive calls are at earlier partitions
in decreasing lexicographic order. The list theorem certifies exact subtraction. -/
noncomputable def descentInventory (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    Multiset (Finset (Fin n)) :=
  descentInput μ d lam - ∑ ν ∈ (earlierShapes lam).attach,
    kostkaCount ν.val (partitionRow lam) • descentInventory μ d ν.val
termination_by (earlierShapes lam).card
decreasing_by exact earlierShapes_lt ν.property

/-- All requested copies of previous lists, with exactly the indicated coefficients. -/
noncomputable def deletionDemand (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    Multiset (Finset (Fin n)) :=
  ∑ ν ∈ earlierShapes lam, kostkaCount ν (partitionRow lam) • descentInventory μ d ν

end DescentInventory

section TableauIndex

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ}

/-- The increasing reading-word key for a standard tableau. -/
def tableauKey (x : SYT lam) : Lex (Fin n → Fin n) := toLex (fun i => x.val i)

/-- The word specifies all entries of the tableau. -/
theorem tableauKey_injective (lam : Nat.Partition n) :
    Function.Injective (tableauKey (lam := lam)) :=
  fun _ _ h => Subtype.ext (Equiv.ext fun i => congrFun (toLex.injective h) i)

/-- Binary order of subsets, padded by bottom-row zeros on the actual descent sets. -/
noncomputable abbrev binaryOrder (n : ℕ) : LinearOrder (Finset (Fin n)) :=
  LinearOrder.lift' descentKey (descentKey_injective n)

/-- The sorted multiset with every occurrence retained. -/
noncomputable def orderedDescents (μ : Nat.Partition n) (d : ℕ) (lam : Nat.Partition n) :
    List (Finset (Fin n)) := by
  let _ := binaryOrder n
  let _ : LE (Finset (Fin n)) := (binaryOrder n).toLE
  exact (descentInventory μ d lam).sort (· ≤ ·)

/-- Tableaux to be ordered at the specified cocharge. -/
abbrev TableauLevel (lam : Nat.Partition n) (d : ℕ) := {x : SYT lam // cocharge x = d}

/-- The order used for the list of tableaux at one cocharge. -/
noncomputable abbrev tableauLevelOrder (lam : Nat.Partition n) (d : ℕ) :
    LinearOrder (TableauLevel lam d) :=
  LinearOrder.lift' (fun x => tableauKey x.val) ((tableauKey_injective lam).comp Subtype.val_injective)

end TableauIndex

section PaddedContent

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ}

/-- A partition followed by any number of zero parts. -/
def PaddedContent (lam : Nat.Partition n) (α : Fin k → ℕ) : Prop :=
  partitionLength lam ≤ k ∧ ∀ a, α a = partitionPaddedRow lam a

/-- Positions occupied by a letter in the original alphabet are unchanged. -/
theorem padWord_content (h : PaddedContent lam α) (w : OutputWord lam) :
    HasContent α (fun i => Fin.castLE h.1 (w.val i)) := by
  intro a
  rw [h.2 a]
  by_cases ha : a.val < partitionLength lam
  · let b : Fin (partitionLength lam) := ⟨a.val,ha⟩
    change _ = partitionRow lam b
    rw [← w.property b]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    rw [Fin.ext_iff, Fin.ext_iff]
    rfl
  · rw [partitionPaddedRow_eq_zero lam (le_of_not_gt ha), Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have he := congrArg Fin.val (Finset.mem_filter.mp hi).2
    exact ha (lt_of_eq_of_lt he.symm (w.val i).isLt)

/-- Any letter that occurs must precede every appended zero part. -/
theorem PaddedContent.letter_lt (h : PaddedContent lam α) (w : ContentWords n α) (i : Fin n) :
    (w.val i).val < partitionLength lam := by
  by_contra! hi
  have hp : 0 < α (w.val i) := by
    rw [← w.property]
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [h.2, partitionPaddedRow_eq_zero lam hi] at hp
  exact lt_irrefl _ hp

/-- The restricted word still has the prescribed content. -/
theorem trimWord_content (h : PaddedContent lam α) (w : ContentWords n α) :
    HasContent (partitionRow lam) (fun i => ⟨(w.val i).val, h.letter_lt w i⟩) := by
  intro a
  have he : α (Fin.castLE h.1 a) = partitionRow lam a := h.2 _
  rw [← he, ← w.property]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  rw [Fin.ext_iff, Fin.ext_iff]
  rfl

/-- The content-preserving equivalence for trailing zeros. -/
def padWord (h : PaddedContent lam α) : OutputWord lam ≃ ContentWords n α where
  toFun w := ⟨_,padWord_content h w⟩
  invFun w := ⟨_,trimWord_content h w⟩
  left_inv _ := rfl
  right_inv _ := rfl

end PaddedContent

section MatchingLevels

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ} {d : ℕ} {D : Finset (Fin n)}

/-- The source of the tableau matching in (12). -/
abbrev TableauPairs (n : ℕ) (α : Fin k → ℕ) :=
  Σ ρ : Nat.Partition n, SSYT ρ α × SYT ρ

end MatchingLevels

section PreferredPairs

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ} {d : ℕ} {D : Finset (Fin n)}

/-- The first group of pairs, tested before the two orders are used. -/
def PreferredPair (p : TableauPairs n α) : Prop := PaddedContent p.1 α

end PreferredPairs

section PairKey

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ} {d : ℕ} {D : Finset (Fin n)}

/-- The lexicographic key specified in the second matching. -/
def pairKey (p : TableauPairs n α) :
    Lex (Fin n → ℕ) ×ₗ (Lex (Fin n → Fin n) ×ₗ Lex (Fin n → Fin k)) :=
  toLex (shapeKey p.1,toLex (tableauKey p.2.2,toLex p.2.1.val.val))

end PairKey

section FillingWeights

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k b : ℕ} {α : Fin k → ℕ}

variable {R : Type*} [CommRing R]

/-- The pair of exponents attached to each filling contributes this weight. -/
noncomputable def fillingWeight (q t : R) (μ : Nat.Partition n) (w : Fin n → Fin k) : R :=
  q ^ inversion μ w * t ^ majorIndex μ w

end FillingWeights

section FillingFunction

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {R : Type*} [CommRing R]

/-- The weighted polynomial in the original entries of the filling. -/
noncomputable def fillingPolynomial (q t : R) (μ : Nat.Partition n) (k : ℕ) :
    MvPolynomial (Fin k) R :=
  ∑ w : Fin n → Fin k, fillingWeight q t μ w • ∏ i, MvPolynomial.X (w i)

end FillingFunction

section ForcedLast

open YoungDiagram

open scoped Classical Matrix

variable {n : ℕ} {lam : Nat.Partition n}

/-- An excluded alternative for 2010, retained for compatibility. -/
def Printed2010 : Prop :=
  ∀ j ∈ exchangeInterval 2 (![2,0,1,0] : Fin 4 → ℕ),
    exchangeExponent 2 (![2,0,1,0] : Fin 4 → ℕ) j 3 = 0 → j = 2

end ForcedLast

end QtKostka.Challenge

namespace QtKostka.Challenge
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- Zero-based rank in the lexicographically ordered cocharge level. -/
noncomputable def rankAt {d : ℕ} (x : TableauLevel lam d) : ℕ :=
  ((@Fintype.orderIsoFinOfCardEq (TableauLevel lam d) (tableauLevelOrder lam d)
    _ _ rfl).toEquiv.symm x).val

/-- Assign the entry at the tableau's rank. The length theorem excludes the default case. -/
noncomputable def assigned (μ : Nat.Partition n) (x : SYT lam) : Finset (Fin n) :=
  (orderedDescents μ (cocharge x) lam)[rankAt (d := cocharge x) ⟨x,rfl⟩]?.getD ∅

/-- Pair the cocharge with the assigned descent set. -/
noncomputable def statistics (μ : Nat.Partition n) (p : TableauPairs n α) :
    ℕ × Finset (Fin n) := (cocharge p.2.2, assigned μ p.2.2)

end QtKostka.Challenge

namespace QtKostka.Challenge
open scoped Classical Matrix

/-- A positive power sum exists and is unique. -/
theorem powers_exist (r : ℕ+) : ∃! P, IsPower r P := by
  sorry

/-- Both plethystic substitutions exist uniquely. -/
theorem substitutions_exist :
    (∃! A, Scales q A) ∧ (∃! B, Scales t B) := by
  sorry

/-- The defining conditions pick out exactly one stable symmetric function. -/
theorem modified_exists_unique {n : ℕ} (μ : Nat.Partition n) :
    ∃! F, IsModified μ F := by
  sorry

/-- There is exactly one column of Schur coefficients, also in degree zero. -/
theorem column_exists_unique {n : ℕ} (μ : Nat.Partition n) :
    ∃! c, IsColumn μ c := by
  sorry

/-- The HHL formula for all finite alphabets. -/
theorem hhl_identity {n : ℕ} (μ : Nat.Partition n) (F : Sym)
    (h : IsModified μ F) (m : ℕ) : letters m F = fillingPolynomial q t μ m := by
  sorry

/-- Theorem 1.1 in the original incidence convention. -/
theorem odd_formula {n : ℕ} (lam μ : Nat.Partition n) (c : Nat.Partition n → K)
    (h : IsColumn μ c) :
    c lam = ∑ w ∈ oddWords lam μ, q ^ inversion μ w.val * t ^ majorIndex μ w.val := by
  sorry

/-- Corollary 1.2 and the evaluation in the polynomial semiring. -/
theorem positivity {n : ℕ} (lam μ : Nat.Partition n) (c : Nat.Partition n → K)
    (h : IsColumn μ c) :
    (∃! p, includeNat p = c lam) ∧
    ∀ p, includeNat p = c lam → MvPolynomial.eval (fun _ => (1 : ℕ)) p = Fintype.card (SYT lam) := by
  sorry

/-- The multiset deletion never requests a missing occurrence. -/
theorem deletion_exact {n : ℕ} (lam μ : Nat.Partition n) (d : ℕ) :
    deletionDemand μ d lam ≤ descentInput μ d lam := by
  sorry

/-- The lists have the same length and optional lookup never reaches its default. -/
theorem ranks_valid {n : ℕ} (lam μ : Nat.Partition n) (d : ℕ) :
    Fintype.card (TableauLevel lam d) = (orderedDescents μ d lam).length ∧
    ∀ x : TableauLevel lam d, rankAt x < (orderedDescents μ d lam).length := by
  sorry

/-- Theorems 1.10 and 6.3, with the order and the padded odd image of the specific matching. -/
theorem tableau_bijection {n k : ℕ} (μ : Nat.Partition n) (α : Fin k → ℕ)
    (hα : IsWeakComposition n α) :
    ∃ e : TableauPairs n α ≃ ContentWords n α,
      (∀ p, descents μ (e p).val = assigned μ p.2.2 ∧
        fillingDegree μ (e p).val = cocharge p.2.2) ∧
      (∀ (lam : Nat.Partition n) (h : PaddedContent lam α) (p : TableauPairs n α),
        OddFilling (lam := lam) μ ((padWord h).symm (e p)) ↔ p.1 = lam) ∧
      (∀ p r, statistics μ p = statistics μ r → (PreferredPair p ↔ PreferredPair r) →
        (fillingKey μ (standardize (e p).val) < fillingKey μ (standardize (e r).val) ↔
          pairKey p < pairKey r)) := by
  sorry

/-- Theorem 1.11. Both exponent inequalities precede the use of natural powers. -/
theorem tableau_formula {n : ℕ} (lam μ : Nat.Partition n) (c : Nat.Partition n → K)
    (h : IsColumn μ c) :
    (∀ x : SYT lam,
      0 ≤ (cocharge x : ℤ) - (degreeShift μ (assigned μ x) : ℤ) ∧
      0 ≤ (majorShift μ (assigned μ x) : ℤ)) ∧
    c lam = ∑ x : SYT lam,
      q ^ (cocharge x - degreeShift μ (assigned μ x)) * t ^ majorShift μ (assigned μ x) := by
  sorry

/-- Theorem 2.12 in every finite alphabet, with the multiplicity given by the exact odd fiber. -/
theorem refined_schur {n : ℕ} (μ : Nat.Partition n) (D : Finset (Fin n)) (d m : ℕ) :
    (refinedPolynomial ℤ μ D d m).IsSymmetric ∧
    refinedPolynomial K μ D d m =
      ∑ lam : Nat.Partition n, ((exactOdd lam μ d D).card : K) • s m lam := by
  sorry

/-- Check the two forced choices and rule out the alternative index two for 2010. -/
theorem printed_branch :
    ¬ Printed2010 ∧
    (exchangeInterval 2 (![1,0,2,0] : Fin 4 → ℕ)).filter
      (fun j => exchangeExponent 2 ![1,0,2,0] j 3 = 0) = {2} ∧
    (exchangeInterval 2 (![2,0,1,0] : Fin 4 → ℕ)).filter
      (fun j => exchangeExponent 2 ![2,0,1,0] j 3 = 0) = {1} := by
  sorry

end QtKostka.Challenge
