module

public import Papers.QtKostka.Separating
public import Papers.QtKostka.FiberDuality

/-!
# First positions in the full filling space

The separating polynomials give inclusion for all integer cutoffs. On
opposite sides of the staircase the two degree counts add to the number
of fillings. Perfect orthogonality gives the same sum for the dimensions,
forcing the inclusion to be an equality.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace Module

variable {n : ℕ} {μ : Nat.Partition n} {d : ℤ} {T : StandardWord n}

/-- The set of all standard fillings of degree at most d. -/
noncomputable def lowFillings (μ : Nat.Partition n) (d : ℤ) : Finset (StandardWord n) :=
  Finset.univ.filter fun T : StandardWord n => (fillingDegree μ T : ℤ) ≤ d

/-- Membership uses the ordinary integer comparison, including negative cutoffs. -/
theorem mem_lowFillings : T ∈ lowFillings μ d ↔ (fillingDegree μ T : ℤ) ≤ d := by
  simp [lowFillings]

/-- Equation (A.1) from the actual separating polynomial. -/
theorem lowFillings_subset (μ : Nat.Partition n) (d : ℤ) : lowFillings μ d ⊆ globalFirst μ d := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (StandardWord n) := fillingOrder μ
  intro T hT
  have hd := mem_lowFillings.mp hT
  obtain ⟨p, hp, hn, hz⟩ := separating μ T
  unfold globalFirst
  apply mem_firstPositions.mpr
  let f := fun S : StandardWord n => MvPolynomial.eval (coordinates μ S) p
  refine ⟨f, (mem_fillingSpace μ (by omega : 0 ≤ d) f).mpr ⟨p, ?_, fun _ => rfl⟩, hn, hz⟩
  exact (Int.ofNat_le.mpr hp).trans hd

/-- Complementation interchanges the omitted fillings and the opposite low fillings. -/
theorem complement_mem_lowFillings (μ : Nat.Partition n) (d : ℤ) (T : StandardWord n) :
    complementWord T ∈ lowFillings μ ((n.choose 2 : ℤ) - d - 1) ↔ T ∉ lowFillings μ d := by
  rw [mem_lowFillings, mem_lowFillings, fillingDegree_complement]
  have := fillingDegree_le μ T
  omega

/-- The two counts on opposite sides of the degree budget add to the full orbit. -/
theorem card_lowFillings_add (μ : Nat.Partition n) (d : ℤ) :
    (lowFillings μ d).card + (lowFillings μ ((n.choose 2 : ℤ) - d - 1)).card =
      Fintype.card (StandardWord n) := by
  classical
  have he : ((lowFillings μ d)ᶜ).card = (lowFillings μ ((n.choose 2 : ℤ) - d - 1)).card := by
    apply Finset.card_bij (fun T _ => complementWord T)
    · exact fun T hT => (complement_mem_lowFillings μ d T).mpr (Finset.mem_compl.mp hT)
    · intro S _ T _ he
      simpa only [complementWord_twice] using congrArg complementWord he
    · intro S hS
      refine ⟨complementWord S, Finset.mem_compl.mpr ?_, complementWord_twice S⟩
      rw [← complement_mem_lowFillings, complementWord_twice]
      exact hS
  rw [← he, Finset.card_add_card_compl]

/-- The cardinality supplied by the first-position theorem of linear algebra. -/
theorem card_globalFirst (μ : Nat.Partition n) (d : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    (globalFirst μ d).card = finrank (ColorField n) (fillingSpace μ d) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : LinearOrder (StandardWord n) := fillingOrder μ
  exact card_firstPositions _

/-- The same addition law for the actual first positions follows from global duality. -/
theorem card_globalFirst_add (μ : Nat.Partition n) (d : ℤ) :
    (globalFirst μ d).card + (globalFirst μ ((n.choose 2 : ℤ) - d - 1)).card =
      Fintype.card (StandardWord n) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have h := Finset.card_le_univ (globalFirst μ d)
  rw [card_globalFirst] at h
  rw [card_globalFirst, card_globalFirst, ← fillingSpace_dual μ d, finrank_orthogonal]
  omega

/-- Equation (A.2), valid for every integer d. -/
theorem globalFirst_eq (μ : Nat.Partition n) (d : ℤ) :
    globalFirst μ d = lowFillings μ d := by
  symm
  apply Finset.eq_of_subset_of_card_le (lowFillings_subset μ d)
  have h := Finset.card_le_card (lowFillings_subset μ ((n.choose 2 : ℤ) - d - 1))
  have hf := card_globalFirst_add μ d
  have hl := card_lowFillings_add μ d
  omega

/-- Exact dimension of the polynomial functions at any cutoff. -/
theorem finrank_fillingSpace (μ : Nat.Partition n) (d : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    finrank (ColorField n) (fillingSpace μ d) = (lowFillings μ d).card :=
  (card_globalFirst μ d).symm.trans (congrArg Finset.card (globalFirst_eq μ d))

end LeanSF.QtKostka
