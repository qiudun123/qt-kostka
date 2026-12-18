module

public import Papers.QtKostka.OrbitDuality

/-!
# First and last positions restrict to intervals

At a word of a fixed descent fiber, being a first position of F is equivalent
to being a first position in the full polynomial space. The analogous statement
for G uses last positions. Perfect duality on the orbit therefore gives perfect
duality on every fiber, without a preliminary formula for its dimension.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace

variable {n : ℕ}

/-- First positions in the global polynomial space, in the order of Definition 3.5. -/
noncomputable def globalFirst (μ : Nat.Partition n) (d : ℤ) : Finset (StandardWord n) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (StandardWord n) := fillingOrder μ
  exact firstPositions (fillingSpace μ d)

/-- Last positions in the same global order. -/
noncomputable def globalLast (μ : Nat.Partition n) (d : ℤ) : Finset (StandardWord n) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (StandardWord n) := fillingOrder μ
  exact lastPositions (fillingSpace μ d)

/-- The first positions of F inside an individual fiber. -/
noncomputable def firstOnFiber (μ : Nat.Partition n) (d : ℤ) (D : Finset (Fin n)) :
    Finset (DescentFiber μ D) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (DescentFiber μ D) := fiberOrder μ D
  exact firstPositions (firstSpace μ d D)

/-- The last positions of G inside an individual fiber. -/
noncomputable def lastOnFiber (μ : Nat.Partition n) (d : ℤ) (D : Finset (Fin n)) :
    Finset (DescentFiber μ D) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (DescentFiber μ D) := fiberOrder μ D
  exact lastPositions (lastSpace μ d D)

variable {μ : Nat.Partition n} {D : Finset (Fin n)}

/-- First positions restrict to the descent interval. This is the last step of
the reduction in Appendix A, independent of any degree calculation. -/
theorem firstOnFiber_iff (T : DescentFiber μ D) (d : ℤ) :
    T ∈ firstOnFiber μ d D ↔ T.val ∈ globalFirst μ d := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (StandardWord n) := fillingOrder μ
  let _ : LinearOrder (DescentFiber μ D) := fiberOrder μ D
  unfold firstOnFiber globalFirst
  rw [mem_firstPositions, mem_firstPositions]
  constructor
  · rintro ⟨f, hf, hft, hz⟩
    obtain ⟨F, hF, hF0, he⟩ := mem_firstSpace.mp hf
    refine ⟨F, hF, (he T).trans_ne hft, ?_⟩
    intro S hS
    have hs := (fillingKey_lt_iff μ S T.val).mp hS
    rw [T.property] at hs
    rcases hs with h | ⟨h, hp⟩
    · exact hF0 S h
    · exact (he ⟨S, h⟩).trans (hz ⟨S, h⟩ hp)
  · rintro ⟨F, hF, hft, hz⟩
    refine ⟨fun U => F U.val, mem_firstSpace.mpr ⟨F, hF, ?_, fun _ => rfl⟩, hft, ?_⟩
    · intro S hs
      apply hz S
      apply (fillingKey_lt_iff μ S T.val).mpr
      exact .inl (by rw [T.property]; exact hs)
    · intro U hu
      exact hz U.val ((fillingKey_lt_iff μ U.val T.val).mpr
        (.inr ⟨U.property.trans T.property.symm, hu⟩))

/-- The analogous relationship for last positions and later vanishing. -/
theorem lastOnFiber_iff (T : DescentFiber μ D) (d : ℤ) :
    T ∈ lastOnFiber μ d D ↔ T.val ∈ globalLast μ d := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (StandardWord n) := fillingOrder μ
  let _ : LinearOrder (DescentFiber μ D) := fiberOrder μ D
  unfold lastOnFiber globalLast
  rw [mem_lastPositions, mem_lastPositions]
  constructor
  · rintro ⟨f, hf, hft, hz⟩
    obtain ⟨F, hF, hF0, he⟩ := mem_lastSpace.mp hf
    refine ⟨F, hF, (he T).trans_ne hft, ?_⟩
    intro S hS
    have hs := (fillingKey_lt_iff μ T.val S).mp hS
    rw [T.property] at hs
    rcases hs with h | ⟨h, hp⟩
    · exact hF0 S h
    · exact (he ⟨S, h.symm⟩).trans (hz ⟨S, h.symm⟩ hp)
  · rintro ⟨F, hF, hft, hz⟩
    refine ⟨fun U => F U.val, mem_lastSpace.mpr ⟨F, hF, ?_, fun _ => rfl⟩, hft, ?_⟩
    · intro S hs
      apply hz S
      apply (fillingKey_lt_iff μ T.val S).mpr
      exact .inl (by rw [T.property]; exact hs)
    · intro U hu
      exact hz U.val ((fillingKey_lt_iff μ T.val U.val).mpr
        (.inr ⟨T.property.trans U.property.symm, hu⟩))

/-- The first and complementary last positions partition the whole orbit. -/
theorem globalLast_iff_not_first (μ : Nat.Partition n) (T : StandardWord n) (d : ℤ) :
    T ∈ globalLast μ ((n.choose 2 : ℤ) - d - 1) ↔ T ∉ globalFirst μ d := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (StandardWord n) := fillingOrder μ
  unfold globalLast globalFirst
  rw [← fillingSpace_dual μ d, lastPositions_orthogonal]
  exact @Finset.mem_compl _ _ _ (fillingOrder μ).toDecidableEq _

/-- Perfect duality between F and G, for any cutoff. -/
theorem firstSpace_dual (μ : Nat.Partition n) (D : Finset (Fin n)) (d : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    orthogonal (firstSpace μ d D) = lastSpace μ ((n.choose 2 : ℤ) - d - 1) D := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (DescentFiber μ D) := fiberOrder μ D
  apply orthogonal_eq_of_positions (lastSpace_le_orthogonal μ D d)
  intro T
  change T ∈ firstOnFiber μ d D ∨ T ∈ lastOnFiber μ ((n.choose 2 : ℤ) - d - 1) D
  rw [firstOnFiber_iff, lastOnFiber_iff, globalLast_iff_not_first]
  exact em _

/-- Corollary 3.9 with the entire descent and degree range. -/
def FiberOrthogonality : Prop :=
  ∀ (n : ℕ) (μ : Nat.Partition n) (D : Finset (Fin n)), D ⊆ descentDomain μ →
    ∀ d : ℤ, -1 ≤ d → d ≤ (n.choose 2 : ℤ) →
      let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
      orthogonal (firstSpace μ d D) = lastSpace μ ((n.choose 2 : ℤ) - d - 1) D

/-- The orthogonal complement of F is precisely the specified space G. -/
theorem fiberOrthogonality : FiberOrthogonality := by
  intro n μ D _ d _ _
  exact firstSpace_dual μ D d

end LeanSF.QtKostka
