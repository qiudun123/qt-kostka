module

public import Papers.QtKostka.Restriction

/-!
# Two triangular families on the permutation orbit

Here only the position tuple is used for ordering, without any descent
conditions. At each word the two products for the opposite orders use
complementary subsets of all pairs. This proves perfect duality directly
and will allow an independent proof of the fiber orthogonality corollary.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial FunctionSpace

variable {n : ℕ}

/-- The pairs descending in the tuple of positions, before any descent-set sorting. -/
def backwardPairs (T : StandardWord n) : Finset (Fin n × Fin n) :=
  (positionPairs n).filter fun p => T.symm p.2.rev < T.symm p.1.rev

/-- The remaining pairs of the same tuple. -/
def forwardPairs (T : StandardWord n) : Finset (Fin n × Fin n) :=
  (positionPairs n).filter fun p => ¬T.symm p.2.rev < T.symm p.1.rev

/-- Together the two products use precisely the staircase number of factors. -/
theorem card_backward_add_forward (T : StandardWord n) :
    (backwardPairs T).card + (forwardPairs T).card = n.choose 2 := by
  rw [backwardPairs, forwardPairs, Finset.card_filter_add_card_filter_not, card_positionPairs]

/-- The first changed position value in a permutation must come from a later index. -/
theorem later_source (S T : StandardWord n) (i : Fin n)
    (hp : ∀ k, k < i → S.symm k.rev = T.symm k.rev)
    (hi : S.symm i.rev ≠ T.symm i.rev) :
    ∃ j : Fin n, i < j ∧ S.symm i.rev = T.symm j.rev := by
  let j := (T (S.symm i.rev)).rev
  have he : S.symm i.rev = T.symm j.rev := by
    simp only [j, Fin.rev_rev, Equiv.symm_apply_apply]
  refine ⟨j, ?_, he⟩
  rcases lt_trichotomy i j with h | h | h
  · exact h
  · exact (hi (by rw [he, h])).elim
  · exact (h.ne (Fin.rev_inj.mp (S.symm.injective ((hp j h).trans he.symm)))).elim

/-- An earlier tuple furnishes a vanishing pair of the first product. -/
theorem earlier_pair {S T : StandardWord n} (h : positionKey S < positionKey T) :
    ∃ p ∈ backwardPairs T, S.symm p.1.rev = T.symm p.2.rev := by
  obtain ⟨i, hp, hi⟩ := h
  obtain ⟨j, hlt, he⟩ := later_source S T i hp hi.ne
  have hij : T.symm j.rev < T.symm i.rev := he ▸
    (show S.symm i.rev < T.symm i.rev from hi)
  refine ⟨(i, j), ?_, he⟩
  simp only [backwardPairs, positionPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and]
  exact ⟨hlt, hij⟩

/-- A later tuple furnishes a vanishing pair of the second product. -/
theorem later_pair {S T : StandardWord n} (h : positionKey T < positionKey S) :
    ∃ p ∈ forwardPairs T, S.symm p.1.rev = T.symm p.2.rev := by
  obtain ⟨i, hp, hi⟩ := h
  obtain ⟨j, hlt, he⟩ := later_source S T i (fun k hk => (hp k hk).symm) hi.ne.symm
  have hij : T.symm i.rev < T.symm j.rev := he ▸
    (show T.symm i.rev < S.symm i.rev from hi)
  refine ⟨(i, j), ?_, he⟩
  simp only [forwardPairs, positionPairs, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, true_and]
  exact ⟨hlt, hij.not_gt⟩

variable {K : Type*} [Field K]

/-- The product for a chosen set of pairs, with constants at the given orbit point. -/
noncomputable def orbitProduct (x : Fin n → K) (T : StandardWord n)
    (s : Finset (Fin n × Fin n)) : MvPolynomial (Fin n) K :=
  ∏ p ∈ s, (X p.1.rev - C (x (T.symm p.2.rev)))

/-- Each factor contributes at most one to the total degree. -/
theorem orbitProduct_degree (x : Fin n → K) (T : StandardWord n)
    (s : Finset (Fin n × Fin n)) : (orbitProduct x T s).totalDegree ≤ s.card := by
  unfold orbitProduct
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _p ∈ s, (1 : ℕ) := by
      refine Finset.sum_le_sum fun p _ => ?_
      exact (totalDegree_sub _ _).trans (by rw [totalDegree_X, totalDegree_C]; decide)
    _ = _ := by simp

/-- The product defines a function in every permitted cutoff. -/
theorem orbitProduct_mem (x : Fin n → K) (T : StandardWord n)
    (s : Finset (Fin n × Fin n)) {d : ℤ} (hd : (s.card : ℤ) ≤ d) :
    evaluateWords x (orbitProduct x T s) ∈ polynomialFunctions x d :=
  (mem_polynomialFunctions (by omega : 0 ≤ d)).mpr
    ⟨_, (Int.ofNat_le.mpr (orbitProduct_degree x T s)).trans hd, rfl⟩

/-- The diagonal value is nonzero when the position values are distinct. -/
theorem orbitProduct_diag {x : Fin n → K} (hx : Function.Injective x) (T : StandardWord n)
    {s : Finset (Fin n × Fin n)} (hs : s ⊆ positionPairs n) :
    evaluateWords x (orbitProduct x T s) T ≠ 0 := by
  rw [evaluateWords_apply, orbitProduct, map_prod, Finset.prod_ne_zero_iff]
  intro p hp
  have hlt := (Finset.mem_filter.mp (hs hp)).2
  rw [map_sub, eval_X, eval_C, wordCoordinates]
  exact sub_ne_zero.mpr (hx.ne (T.symm.injective.ne (Fin.rev_injective.ne hlt.ne)))

/-- A single matched position kills the whole product. -/
theorem orbitProduct_vanish (x : Fin n → K) (T S : StandardWord n)
    {s : Finset (Fin n × Fin n)} (hs : ∃ p ∈ s, S.symm p.1.rev = T.symm p.2.rev) :
    evaluateWords x (orbitProduct x T s) S = 0 := by
  obtain ⟨p, hp, he⟩ := hs
  rw [evaluateWords_apply, orbitProduct, map_prod]
  apply Finset.prod_eq_zero hp
  rw [map_sub, eval_X, eval_C, wordCoordinates, he, sub_self]

/-- Perfect duality on the whole orbit, prior to sorting the descent fibers. -/
theorem polynomialFunctions_dual [CharP K 2] {x : Fin n → K} (hx : Function.Injective x)
    (d : ℤ) :
    orthogonal (polynomialFunctions x d) = polynomialFunctions x ((n.choose 2 : ℤ) - d - 1) := by
  let _ : LinearOrder (StandardWord n) := LinearOrder.lift' positionKey (positionKey_injective n)
  apply orthogonal_eq_of_positions (polynomialFunctions_orthogonal x d)
  intro T
  by_cases h : ((backwardPairs T).card : ℤ) ≤ d
  · left
    refine mem_firstPositions.mpr ⟨_, orbitProduct_mem x T _ h,
      orbitProduct_diag hx T (Finset.filter_subset _ _), ?_⟩
    intro S hS
    exact orbitProduct_vanish x T S (earlier_pair hS)
  · right
    have := card_backward_add_forward T
    have h' : ((forwardPairs T).card : ℤ) ≤ (n.choose 2 : ℤ) - d - 1 := by omega
    refine mem_lastPositions.mpr ⟨_, orbitProduct_mem x T _ h',
      orbitProduct_diag hx T (Finset.filter_subset _ _), ?_⟩
    intro S hS
    exact orbitProduct_vanish x T S (later_pair hS)

/-- Equality in global orthogonality at the column labels of the partition. -/
theorem fillingSpace_dual (μ : Nat.Partition n) (d : ℤ) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    orthogonal (fillingSpace μ d) = fillingSpace μ ((n.choose 2 : ℤ) - d - 1) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  let _ : CharP (ColorField n) 2 := colorField_charP n
  exact polynomialFunctions_dual (x := readingValues μ)
    ((boxValue_injective μ).comp (reading μ).injective) d

end LeanSF.QtKostka
