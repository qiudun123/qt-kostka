module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# First and last positions of subspaces on a finite chain

A position occurs if it is the least or greatest nonzero coordinate of some
member of the subspace. Evaluation on the set of first positions separates
vectors. Vectors with distinct first positions are linearly independent.
Under the ordinary bilinear dot product, duality interchanges first and last
positions and takes the complement. No positivity assumption is used.
-/

@[expose] public section

namespace LeanSF.FunctionSpace

open Module

variable {K A : Type*} [Field K] [Fintype A]

/-- The bilinear dot product on functions on a finite type, over any field. -/
noncomputable def pairing (K A : Type*) [Field K] [Fintype A] :
    LinearMap.BilinForm K (A → K) := dotProductBilin K K

/-- Coordinate formula for the pairing. -/
theorem pairing_apply (f g : A → K) :
    pairing K A f g = ∑ a, f a * g a := rfl

/-- The dot product is symmetric, including over fields of characteristic two. -/
theorem pairing_isSymm (K A : Type*) [Field K] [Fintype A] :
    (pairing K A).IsSymm := ⟨fun f g => dotProduct_comm f g⟩

/-- Pairing with single-coordinate vectors detects each coordinate. -/
theorem pairing_nondegenerate (K A : Type*) [Field K] [Fintype A] :
    (pairing K A).Nondegenerate := by
  classical
  constructor
  · intro f h
    funext a
    exact (dotProduct_single_one f a).symm.trans (h (Pi.single a 1))
  · intro g h
    funext a
    rw [Pi.zero_apply, ← dotProduct_single_one g a, dotProduct_comm]
    exact h (Pi.single a 1)

/-- Right orthogonal complement for the dot product. -/
noncomputable def orthogonal (V : Submodule K (A → K)) : Submodule K (A → K) :=
  (pairing K A).orthogonal V

/-- Membership in the orthogonal complement expressed as vanishing sums. -/
theorem mem_orthogonal {V : Submodule K (A → K)} {g : A → K} :
    g ∈ orthogonal V ↔ ∀ f ∈ V, ∑ a, f a * g a = 0 := Iff.rfl

/-- The dimension of the orthogonal complement is the codimension. -/
theorem finrank_orthogonal (V : Submodule K (A → K)) :
    finrank K (orthogonal V) = Fintype.card A - finrank K V := by
  rw [orthogonal, LinearMap.BilinForm.finrank_orthogonal (pairing_nondegenerate K A),
    finrank_pi]

/-- Orthogonal complementation is involutive for this pairing. -/
theorem orthogonal_orthogonal (V : Submodule K (A → K)) :
    orthogonal (orthogonal V) = V :=
  LinearMap.BilinForm.orthogonal_orthogonal (pairing_nondegenerate K A)
    (pairing_isSymm K A).isRefl V

variable [LinearOrder A]

/-- First nonzero coordinate of a function. Zero has no such coordinate. -/
def IsFirst (f : A → K) (a : A) : Prop := f a ≠ 0 ∧ ∀ b < a, f b = 0

/-- Last nonzero coordinate of a function. -/
def IsLast (f : A → K) (a : A) : Prop := f a ≠ 0 ∧ ∀ b > a, f b = 0

/-- First positions realized in a subspace. -/
noncomputable def firstPositions (V : Submodule K (A → K)) : Finset A := by
  classical
  exact Finset.univ.filter fun a => ∃ f ∈ V, IsFirst f a

/-- Last positions realized in a subspace, equivalently first positions in reverse order. -/
noncomputable def lastPositions (V : Submodule K (A → K)) : Finset A :=
  firstPositions (A := Aᵒᵈ) V

/-- A first position is witnessed by a function of the subspace. -/
theorem mem_firstPositions {V : Submodule K (A → K)} {a : A} :
    a ∈ firstPositions V ↔ ∃ f ∈ V, IsFirst f a := by
  classical
  simp only [firstPositions, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A last position is witnessed by a function of the subspace. -/
theorem mem_lastPositions {V : Submodule K (A → K)} {a : A} :
    a ∈ lastPositions V ↔ ∃ f ∈ V, IsLast f a :=
  mem_firstPositions (A := Aᵒᵈ)

/-- Enlarging a subspace preserves every realized first position. -/
theorem firstPositions_mono {U V : Submodule K (A → K)} (h : U ≤ V) :
    firstPositions U ⊆ firstPositions V := by
  intro a ha
  obtain ⟨f, hf, hfa⟩ := mem_firstPositions.mp ha
  exact mem_firstPositions.mpr ⟨f, h hf, hfa⟩

/-- Enlarging a subspace preserves every realized last position. -/
theorem lastPositions_mono {U V : Submodule K (A → K)} (h : U ≤ V) :
    lastPositions U ⊆ lastPositions V :=
  firstPositions_mono (A := Aᵒᵈ) h

/-- Every nonzero function on the chain has a first position. -/
theorem exists_first {f : A → K} (hf : f ≠ 0) : ∃ a, IsFirst f a := by
  classical
  let s := Finset.univ.filter fun a => f a ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hf
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  refine ⟨s.min' hs, (Finset.mem_filter.mp (s.min'_mem hs)).2, ?_⟩
  intro b hb
  by_contra h
  exact (not_le.mpr hb) (s.min'_le b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

/-- Evaluation at the first positions is injective. -/
theorem evaluate_first_injective (V : Submodule K (A → K)) :
    Function.Injective (fun f : V => fun a : ↥(firstPositions V) => f.val a.val) := by
  intro f g h
  ext a
  by_contra ne
  have nz : f.val - g.val ≠ 0 :=
    fun he => ne (congrFun (sub_eq_zero.mp he) a)
  obtain ⟨b, hb⟩ := exists_first nz
  have hm : b ∈ firstPositions V :=
    mem_firstPositions.mpr ⟨_, V.sub_mem f.property g.property, hb⟩
  exact hb.1 (sub_eq_zero.mpr (congrFun h ⟨b, hm⟩))

/-- First positions give an upper bound on dimension via coordinate evaluation. -/
theorem finrank_le_card_firstPositions (V : Submodule K (A → K)) :
    finrank K V ≤ (firstPositions V).card := by
  let ev : V →ₗ[K] (↥(firstPositions V) → K) :=
    LinearMap.pi fun a => (LinearMap.proj a.val).comp V.subtype
  have h : Function.Injective ev := evaluate_first_injective V
  simpa only [finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective h

omit [Fintype A] in
/-- Representatives of distinct first positions are linearly independent. -/
theorem linearIndependent_of_first {V : Submodule K (A → K)} {s : Finset A}
    (v : ↥s → V) (hv : ∀ a, IsFirst (v a).val a.val) : LinearIndependent K v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a
  by_contra ha
  let t := Finset.univ.filter fun i => c i ≠ 0
  have ht : t.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  let j := t.min' ht
  have hj : c j ≠ 0 := (Finset.mem_filter.mp (t.min'_mem ht)).2
  let ev : V →ₗ[K] K := (LinearMap.proj j.val).comp V.subtype
  have hz := congrArg ev hc
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hz
  · rw [map_smul, smul_eq_mul] at hz
    exact mul_ne_zero hj (hv j).1 hz
  · intro i _ hij
    rw [map_smul, smul_eq_mul]
    by_cases hi : c i = 0
    · rw [hi, zero_mul]
    · have le : j ≤ i := t.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      exact mul_eq_zero_of_right _ ((hv i).2 _ (show j < i from lt_of_le_of_ne le (Ne.symm hij)))

/-- Exactly as many first positions occur as the dimension of the space. -/
theorem card_firstPositions (V : Submodule K (A → K)) :
    (firstPositions V).card = finrank K V := by
  classical
  have h (a : ↥(firstPositions V)) : ∃ f : V, IsFirst f.val a.val := by
    obtain ⟨f, hf, hfa⟩ := mem_firstPositions.mp a.property
    exact ⟨⟨f, hf⟩, hfa⟩
  choose v hv using h
  apply Nat.le_antisymm _ (finrank_le_card_firstPositions V)
  simpa only [Fintype.card_coe] using
    (linearIndependent_of_first v hv).fintype_card_le_finrank

/-- Reversing the order gives the same dimension count for last positions. -/
theorem card_lastPositions (V : Submodule K (A → K)) :
    (lastPositions V).card = finrank K V :=
  card_firstPositions (A := Aᵒᵈ) V

/-- A first position and the same last position make the dot product nonzero. -/
theorem pairing_ne_zero_of_first_last {a : A} {f g : A → K}
    (hf : IsFirst f a) (hg : IsLast g a) : pairing K A f g ≠ 0 := by
  rw [pairing_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · exact mul_ne_zero hf.1 hg.1
  · intro b _ h
    rcases lt_or_gt_of_ne h with hb | hb
    · rw [hf.2 b hb, zero_mul]
    · rw [hg.2 b hb, mul_zero]

/-- Last positions of the orthogonal complement are precisely the missing first positions. -/
theorem lastPositions_orthogonal (V : Submodule K (A → K)) :
    lastPositions (orthogonal V) = (firstPositions V)ᶜ := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    apply Finset.mem_compl.mpr
    intro h
    obtain ⟨f, hf, hfa⟩ := mem_firstPositions.mp h
    obtain ⟨g, hg, hga⟩ := mem_lastPositions.mp ha
    exact pairing_ne_zero_of_first_last hfa hga ((mem_orthogonal.mp hg) _ hf)
  · rw [Finset.card_compl, card_firstPositions, card_lastPositions, finrank_orthogonal]

/-- Orthogonal subspaces are complementary for the pairing if each position
is realized as a first position of the first space or a last position of the second.
This works for isotropic subspaces as well. -/
theorem orthogonal_eq_of_positions {V W : Submodule K (A → K)} (h : W ≤ orthogonal V)
    (cover : ∀ a, a ∈ firstPositions V ∨ a ∈ lastPositions W) :
    orthogonal V = W := by
  symm
  apply Submodule.eq_of_le_of_finrank_le h
  rw [← card_lastPositions, ← card_lastPositions, lastPositions_orthogonal]
  apply Finset.card_le_card
  intro a ha
  exact (cover a).resolve_left (Finset.mem_compl.mp ha)

end LeanSF.FunctionSpace
