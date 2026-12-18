module

public import Papers.QtKostka.Diagram
public import Papers.QtKostka.ColorBasis
public import Papers.QtKostka.PolynomialFunctions

/-!
# Coordinates of a standard filling

The evaluation points use the column labels of the partition itself. We
derive their separation, their vertical adjacency relation, and the
orthogonality of the actual spaces in the paper.
-/

@[expose] public section

namespace LeanSF.QtKostka

open FunctionSpace

variable {n : ℕ}

/-- The extension has characteristic two. -/
theorem colorField_charP (n : ℕ) : CharP (ColorField n) 2 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact CharP.of_ringHom_of_ne_zero (AdjoinRoot.of (colorPolynomial n)) 2 (by decide)

/-- All the box labels fit strictly inside a single period. -/
theorem boxLabel_lt {μ : Nat.Partition n} (u : Cell μ) : boxLabel u < colorModulus n :=
  (boxLabel_bounds u).2.2.trans_lt (twice_lt_colorModulus n)

/-- The value attached to a cell in the specialization. -/
noncomputable def boxValue {μ : Nat.Partition n} (u : Cell μ) : ColorField n :=
  tau n ^ boxLabel u

/-- A box value is nonzero. -/
theorem boxValue_ne_zero {μ : Nat.Partition n} (u : Cell μ) : boxValue u ≠ 0 := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact pow_ne_zero _ ((tau_isPrimitiveRoot n).ne_zero (Nat.ne_zero_of_lt (boxLabel_lt u)))

/-- The cell values are pairwise distinct. -/
theorem boxValue_injective (μ : Nat.Partition n) : Function.Injective (boxValue (μ := μ)) :=
  fun u v h => boxLabel_injective μ
    ((tau_isPrimitiveRoot n).pow_inj (boxLabel_lt u) (boxLabel_lt v) h)

/-- Stepping down a column multiplies the value by the Hecke parameter. -/
theorem boxValue_below {μ : Nat.Partition n} (u : Cell μ) (h : 0 < u.val.1) :
    boxValue (below u h) = tau n * boxValue u := by
  rw [boxValue, boxLabel_below, pow_succ', boxValue]

/-- Position values in the reading word, in order. -/
noncomputable def readingValues (μ : Nat.Partition n) (i : Fin n) : ColorField n :=
  boxValue (reading μ i)

/-- The coordinate with index j uses the unique position occupied by j. -/
noncomputable def coordinates (μ : Nat.Partition n) (T : StandardWord n) :
    Fin n → ColorField n := wordCoordinates (readingValues μ) T

/-- Equation (25) in terms of the cell labeling. -/
theorem coordinates_apply (μ : Nat.Partition n) (T : StandardWord n) (j : Fin n) :
    coordinates μ T j = tau n ^ boxLabel (reading μ (T.symm j)) := rfl

/-- The transposition formula of Section 4, for any two indices. -/
theorem coordinates_switch (μ : Nat.Partition n) (T : StandardWord n) (i j k : Fin n) :
    coordinates μ (switchLetters i j T) k = coordinates μ T (Equiv.swap i j k) :=
  wordCoordinates_switch _ T i j k

/-- The coordinates are precisely the cell values. -/
theorem range_coordinates (μ : Nat.Partition n) (T : StandardWord n) :
    Set.range (coordinates μ T) = Set.range (boxValue (μ := μ)) := by
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨reading μ (T.symm i), rfl⟩
  · rintro ⟨u, rfl⟩
    refine ⟨T ((reading μ).symm u), ?_⟩
    rw [coordinates_apply, T.symm_apply_apply, Equiv.apply_symm_apply, boxValue]

/-- Every standard filling has distinct coordinates. -/
theorem coordinates_injective (μ : Nat.Partition n) (T : StandardWord n) :
    Function.Injective (coordinates μ T) :=
  (boxValue_injective μ).comp ((reading μ).injective.comp T.symm.injective)

/-- The space in Definition 3.4 at an integer cutoff, including negative degrees. -/
noncomputable def fillingSpace (μ : Nat.Partition n) (d : ℤ) :
    Submodule (ColorField n) (StandardWord n → ColorField n) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact polynomialFunctions (readingValues μ) d

/-- At nonnegative degrees the space is exactly polynomial evaluation on the given coordinates. -/
theorem mem_fillingSpace (μ : Nat.Partition n) {d : ℤ} (hd : 0 ≤ d)
    (f : StandardWord n → ColorField n) : f ∈ fillingSpace μ d ↔
      ∃ p : MvPolynomial (Fin n) (ColorField n), (p.totalDegree : ℤ) ≤ d ∧
        ∀ T, f T = MvPolynomial.eval (coordinates μ T) p := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  rw [fillingSpace, mem_polynomialFunctions hd]
  refine exists_congr fun p => and_congr Iff.rfl ?_
  rw [funext_iff]
  simp only [evaluateWords_apply, coordinates, eq_comm]

/-- All negative cutoffs give the zero subspace. -/
theorem fillingSpace_neg (μ : Nat.Partition n) {d : ℤ} (hd : d < 0) : fillingSpace μ d = ⊥ := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact polynomialFunctions_neg (readingValues μ) hd

/-- Lemma 3.8 with the specified integer range and the original field. -/
def GlobalOrthogonality : Prop :=
  ∀ (n : ℕ) (μ : Nat.Partition n) (d : ℤ), -1 ≤ d → d ≤ (n.choose 2 : ℤ) →
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    fillingSpace μ ((n.choose 2 : ℤ) - d - 1) ≤ orthogonal (fillingSpace μ d)

/-- The global orthogonality inclusion, including the two endpoint cases. -/
theorem globalOrthogonality : GlobalOrthogonality := by
  intro n μ d _ _
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  exact polynomialFunctions_orthogonal (readingValues μ) d

end LeanSF.QtKostka
