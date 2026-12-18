module

public import Papers.QtKostka.MarkedSymmetric

/-!
# Cuts of standard fillings in reading order

The signed library places equal positive letters in reverse rank order.
Use reverse reading rank to obtain increasing ties for positives and
decreasing ties for negatives. The cut vector uses the original two
statistics on each permutation.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField FundamentalWords FundamentalPolynomials
open SignedAlphabet FundamentalShuffle FundamentalSymmetricCompatibility
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {A : Type}

/-- Standardization in the auxiliary signed alphabet with the reading convention. -/
noncomputable def signedRank [LinearOrder A] (w : Fin n → Letter A) : StandardWord n :=
  SignedStandardization.standardize Fin.revPerm w

/-- Signed inversions on a forward pair of cells use the negative tie rule. -/
theorem signedRank_lt [LinearOrder A] (w : Fin n → Letter A) {a b : Fin n} (h : a < b) :
    signedRank w b < signedRank w a ↔ Precedes (w b) (w a) :=
  (SignedStandardization.precedes_iff_standardize_lt Fin.revPerm w
    (Fin.rev_lt_rev.mpr h)).symm

/-- On ordinary words every tie is resolved by increasing reading position. -/
theorem signedRank_positive (w : Fin n → Fin k) :
    signedRank (positive ∘ w) = standardize w := by
  apply standardWord_ext
  intro i j
  rw [signedRank, SignedStandardization.standardize_lt_iff, standardize_lt]
  simp [Function.comp_apply, positive, IsNegative, Prod.Lex.toLex_lt_toLex, Fin.revPerm_apply,
    Fin.rev_lt_rev]

/-- Record a weighted sum over all standard fillings as a vector indexed by cuts. -/
noncomputable def fillingCuts (μ : Nat.Partition n) : Cuts n → RationalFunction :=
  ∑ T : StandardWord n, fillingWeight q t μ T • Pi.single (ascents Fin.revPerm T) 1

/-- A fundamental polynomial is the sum over one standardization fiber. -/
theorem signedRank_fiber [LinearOrder A] [Fintype A]
    (W : Letter A → MvPolynomial (Fin k) RationalFunction) (T : StandardWord n) :
    let _ := SignedAlphabet.fintype A
    weightedFundamental W n (ascents Fin.revPerm T) =
      ∑ w : Fin n → Letter A, if signedRank w = T then ∏ j, W (w j) else 0 := by
  let _ := SignedAlphabet.fintype A
  let e : (Fin n → Letter A) ≃ (Fin n → Letter A) :=
    { toFun := fun w => w ∘ T.symm
      invFun := fun w => w ∘ T
      left_inv := by intro w; funext j; simp
      right_inv := by intro w; funext j; simp }
  dsimp only
  symm
  unfold weightedFundamental
  apply Fintype.sum_equiv e
  intro w
  change (if signedRank w = T then _ else 0) =
    if IsSigned (ascents Fin.revPerm T) (w ∘ T.symm) then _ else 0
  simp only [signedRank, standardize_eq_iff_isSigned]
  split_ifs
  · exact (T.symm.prod_comp (fun j => W (w j))).symm
  · rfl

/-- Sum the fibers with their actual inversion and major-index weights. -/
theorem orderedRealize_fillingCuts [LinearOrder A] [Fintype A]
    (W : Letter A → MvPolynomial (Fin k) RationalFunction) (μ : Nat.Partition n) :
    let _ := SignedAlphabet.fintype A
    orderedRealize W n (fillingCuts μ) =
      ∑ w : Fin n → Letter A, fillingWeight q t μ (signedRank w) • ∏ j, W (w j) := by
  let _ := SignedAlphabet.fintype A
  simp only [fillingCuts, map_sum, map_smul, orderedRealize_single, signedRank_fiber, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

end LeanSF.QtKostka
