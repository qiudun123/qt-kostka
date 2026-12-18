module

public import SymmetricFunctions.FundamentalCoefficientMatrix
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! Ordinary and signed finite fundamental polynomials obey the same actual shuffle rule. -/

@[expose] public section

namespace LeanSF.FundamentalShuffle

open FundamentalWords SignedAlphabet

variable {m n : ℕ}

theorem perm_eq_iff_lt (σ τ : Equiv.Perm (Fin n)) :
    σ = τ ↔ ∀ i j, σ i < σ j ↔ τ i < τ j := by
  constructor
  · rintro rfl i j
    rfl
  · intro h
    have hs : FiniteKeyRank.rank σ σ.injective = σ := by
      rw [FiniteKeyRank.rank_eq_iff]
      intro i j hij
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hij
    rw [← hs, FiniteKeyRank.rank_eq_iff]
    intro i j hij
    apply (h _ _).mpr
    simpa only [Equiv.apply_symm_apply] using hij

def IsShuffle (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (π : Equiv.Perm (Fin (m + n))) : Prop :=
  (∀ i j, π (Fin.castAdd n i) < π (Fin.castAdd n j) ↔ σ i < σ j) ∧
    (∀ i j, π (Fin.natAdd m i) < π (Fin.natAdd m j) ↔ τ i < τ j)

noncomputable def shuffles (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    Finset (Equiv.Perm (Fin (m + n))) := by
  classical
  exact Finset.univ.filter (IsShuffle σ τ)

theorem standardize_restrict_left {α : Type*} [LinearOrder α]
    (w : Fin (m + n) → Letter α) (i j : Fin m) :
    SignedStandardization.standardize (Equiv.refl _) (w ∘ Fin.castAdd n) i <
        SignedStandardization.standardize (Equiv.refl _) (w ∘ Fin.castAdd n) j ↔
      SignedStandardization.standardize (Equiv.refl _) w (Fin.castAdd n i) <
        SignedStandardization.standardize (Equiv.refl _) w (Fin.castAdd n j) := by
  have h (i j : Fin m) : Fin.castAdd n i < Fin.castAdd n j ↔ i < j := Iff.rfl
  simp only [SignedStandardization.standardize_lt_iff, Function.comp_apply, Equiv.refl_apply, h]

theorem standardize_restrict_right {α : Type*} [LinearOrder α]
    (w : Fin (m + n) → Letter α) (i j : Fin n) :
    SignedStandardization.standardize (Equiv.refl _) (w ∘ Fin.natAdd m) i <
        SignedStandardization.standardize (Equiv.refl _) (w ∘ Fin.natAdd m) j ↔
      SignedStandardization.standardize (Equiv.refl _) w (Fin.natAdd m i) <
        SignedStandardization.standardize (Equiv.refl _) w (Fin.natAdd m j) := by
  simp only [SignedStandardization.standardize_lt_iff, Function.comp_apply, Equiv.refl_apply,
    Fin.natAdd_lt_natAdd_iff]

theorem restrictions_iff_isShuffle {α : Type*} [LinearOrder α]
    (w : Fin (m + n) → Letter α) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    (SignedStandardization.standardize (Equiv.refl _) (w ∘ Fin.castAdd n) = σ ∧
      SignedStandardization.standardize (Equiv.refl _) (w ∘ Fin.natAdd m) = τ) ↔
      IsShuffle σ τ (SignedStandardization.standardize (Equiv.refl _) w) := by
  rw [perm_eq_iff_lt, perm_eq_iff_lt]
  simp only [standardize_restrict_left, standardize_restrict_right, IsShuffle]

noncomputable def weightedFundamental {α A : Type*} [LinearOrder α] [Fintype α]
    [CommSemiring A] (weight : Letter α → A) (n : ℕ) (S : Finset (Fin (n - 1))) : A := by
  classical
  letI := SignedAlphabet.fintype α
  exact ∑ w : Fin n → Letter α, if IsSigned S w then ∏ i, weight (w i) else 0

noncomputable def weightedFiber {α A : Type*} [LinearOrder α] [Fintype α]
    [CommSemiring A] (weight : Letter α → A) (σ : Equiv.Perm (Fin n)) : A := by
  classical
  letI := SignedAlphabet.fintype α
  exact ∑ w : Fin n → Letter α,
    if SignedStandardization.standardize (Equiv.refl _) w = σ then ∏ i, weight (w i) else 0

theorem weightedFiber_eq_fundamental {α A : Type*} [LinearOrder α] [Fintype α]
    [CommSemiring A] (weight : Letter α → A) (σ : Equiv.Perm (Fin n)) :
    weightedFiber weight σ = weightedFundamental weight n (ascents (Equiv.refl _) σ) := by
  classical
  let _ := SignedAlphabet.fintype α
  let e : (Fin n → Letter α) ≃ (Fin n → Letter α) :=
    { toFun := fun w => w ∘ σ.symm
      invFun := fun w => w ∘ σ
      left_inv := by intro w; funext i; simp
      right_inv := by intro w; funext i; simp }
  unfold weightedFiber weightedFundamental
  apply Fintype.sum_equiv e
  intro w
  change (if SignedStandardization.standardize (Equiv.refl _) w = σ then _ else 0) =
    if IsSigned (ascents (Equiv.refl _) σ) (w ∘ σ.symm) then _ else 0
  simp only [standardize_eq_iff_isSigned]
  split_ifs
  · exact (σ.symm.prod_comp (fun i => weight (w i))).symm
  · rfl

theorem weightedFiber_mul {α A : Type*} [LinearOrder α] [Fintype α]
    [CommSemiring A] (weight : Letter α → A)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    weightedFiber weight σ * weightedFiber weight τ =
      ∑ π ∈ shuffles σ τ, weightedFiber weight π := by
  classical
  let _ := SignedAlphabet.fintype α
  simp only [shuffles, Finset.sum_filter]
  have happend : weightedFiber weight σ * weightedFiber weight τ =
      ∑ w : Fin (m + n) → Letter α,
        if SignedStandardization.standardize (Equiv.refl _) (w ∘ Fin.castAdd n) = σ ∧
            SignedStandardization.standardize (Equiv.refl _) (w ∘ Fin.natAdd m) = τ
          then ∏ i, weight (w i) else 0 := by
    unfold weightedFiber
    rw [Finset.sum_mul_sum]
    let f : (Fin m → Letter α) × (Fin n → Letter α) → A := fun p =>
      (if SignedStandardization.standardize (Equiv.refl _) p.1 = σ then ∏ i, weight (p.1 i) else 0) *
        (if SignedStandardization.standardize (Equiv.refl _) p.2 = τ then ∏ i, weight (p.2 i) else 0)
    change (∑ u, ∑ v, f (u, v)) = _
    rw [← Fintype.sum_prod_type f]
    apply Fintype.sum_equiv (Fin.appendEquiv m n)
    rintro ⟨u, v⟩
    change (if SignedStandardization.standardize (Equiv.refl _) u = σ then _ else 0) *
        (if SignedStandardization.standardize (Equiv.refl _) v = τ then _ else 0) =
      if SignedStandardization.standardize (Equiv.refl _) (Fin.append u v ∘ Fin.castAdd n) = σ ∧
          SignedStandardization.standardize (Equiv.refl _) (Fin.append u v ∘ Fin.natAdd m) = τ
        then _ else 0
    have hl : Fin.append u v ∘ Fin.castAdd n = u := by funext i; simp
    have hr : Fin.append u v ∘ Fin.natAdd m = v := by funext i; simp
    rw [hl, hr]
    have hp : (∏ i, weight (Fin.append u v i)) =
        (∏ i, weight (u i)) * ∏ i, weight (v i) := by
      rw [Fin.prod_univ_add]
      simp
    by_cases hu : SignedStandardization.standardize (Equiv.refl _) u = σ <;>
      by_cases hv : SignedStandardization.standardize (Equiv.refl _) v = τ <;> simp [hu, hv, hp]
  rw [happend]
  simp only [restrictions_iff_isShuffle]
  have hcollect (w : Fin (m + n) → Letter α) :
      (if IsShuffle σ τ (SignedStandardization.standardize (Equiv.refl _) w)
        then ∏ i, weight (w i) else 0) =
      ∑ π : Equiv.Perm (Fin (m + n)),
        if IsShuffle σ τ π then
          if SignedStandardization.standardize (Equiv.refl _) w = π then ∏ i, weight (w i) else 0
        else 0 := by
    rw [Finset.sum_eq_single (SignedStandardization.standardize (Equiv.refl _) w)]
    · simp
    · intro π _ hne
      by_cases hp : IsShuffle σ τ π <;> simp [hp, Ne.symm hne]
    · simp
  simp_rw [hcollect]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro π _
  by_cases hp : IsShuffle σ τ π <;> simp [hp, weightedFiber]

theorem weightedFundamental_mul {α A : Type*} [LinearOrder α] [Fintype α]
    [CommSemiring A] (weight : Letter α → A)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    weightedFundamental weight m (ascents (Equiv.refl _) σ) *
        weightedFundamental weight n (ascents (Equiv.refl _) τ) =
      ∑ π ∈ shuffles σ τ,
        weightedFundamental weight (m + n) (ascents (Equiv.refl _) π) := by
  simpa only [weightedFiber_eq_fundamental] using weightedFiber_mul weight σ τ

noncomputable def positiveWeight (R : Type*) [CommRing R] {α : Type*}
    (c : Letter α) : MvPolynomial α R := by
  classical
  exact if IsNegative c then 0 else MvPolynomial.X (value c)

theorem weightedFundamental_positive (R : Type*) [CommRing R] (n N : ℕ)
    (S : Finset (Fin (n - 1))) :
    weightedFundamental (positiveWeight R) n S =
      FundamentalPolynomials.fundamental R n N S := by
  classical
  let _ := SignedAlphabet.fintype (Fin N)
  let posWord : (Fin n → Fin N) → (Fin n → Letter (Fin N)) := fun w => positive ∘ w
  have hinj : Function.Injective posWord := by
    intro w v h
    exact funext (fun i => congrArg value (congrFun h i))
  symm
  unfold FundamentalPolynomials.fundamental weightedFundamental
  apply Fintype.sum_of_injective posWord hinj
  · intro w hw
    by_cases hs : IsSigned S w
    · rw [ite_eq_left hs]
      have hex : ∃ i, IsNegative (w i) := by
        by_contra h
        push Not at h
        apply hw
        refine ⟨value ∘ w, funext fun i => ?_⟩
        change toLex ((ofLex (w i)).1, true) = w i
        have hi : (ofLex (w i)).2 = true := Bool.eq_true_of_not_eq_false (h i)
        rw [← hi]
        exact toLex_ofLex _
      obtain ⟨i, hi⟩ := hex
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [positiveWeight, hi]
    · exact ite_eq_right hs
  · intro w
    simp [posWord, positive_isSigned_iff, positiveWeight, IsNegative, positive, value]

theorem weightedFundamental_signed (R : Type*) [CommRing R] (rho : R) (n N : ℕ)
    (S : Finset (Fin (n - 1))) :
    weightedFundamental (SignedAlphabet.weight rho) n S =
      FundamentalPolynomials.signedFundamental R rho n N S := rfl

theorem fundamental_mul (R : Type*) [CommRing R] (N : ℕ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    FundamentalPolynomials.fundamental R m N (ascents (Equiv.refl _) σ) *
        FundamentalPolynomials.fundamental R n N (ascents (Equiv.refl _) τ) =
      ∑ π ∈ shuffles σ τ,
        FundamentalPolynomials.fundamental R (m + n) N (ascents (Equiv.refl _) π) := by
  simpa only [weightedFundamental_positive] using
    weightedFundamental_mul (positiveWeight R (α := Fin N)) σ τ

theorem signedFundamental_mul (R : Type*) [CommRing R] (rho : R) (N : ℕ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    FundamentalPolynomials.signedFundamental R rho m N (ascents (Equiv.refl _) σ) *
        FundamentalPolynomials.signedFundamental R rho n N (ascents (Equiv.refl _) τ) =
      ∑ π ∈ shuffles σ τ,
        FundamentalPolynomials.signedFundamental R rho (m + n) N (ascents (Equiv.refl _) π) := by
  simpa only [weightedFundamental_signed] using
    weightedFundamental_mul (SignedAlphabet.weight (α := Fin N) rho) σ τ

noncomputable def cutKey (S : Finset (Fin (n - 1))) (i : Fin n) : Fin n ×ₗ Fin n :=
  toLex (FundamentalPolynomials.runWord le_rfl S i, Fin.rev i)

theorem cutKey_injective (S : Finset (Fin (n - 1))) : Function.Injective (cutKey S) := by
  intro i j h
  exact Fin.rev_injective (congrArg (fun x => (ofLex x).2) h)

noncomputable def cutPermutation (S : Finset (Fin (n - 1))) : Equiv.Perm (Fin n) :=
  (FiniteKeyRank.rank (cutKey S) (cutKey_injective S)).symm

theorem ascents_cutPermutation (S : Finset (Fin (n - 1))) :
    ascents (Equiv.refl _) (cutPermutation S) = S := by
  classical
  ext i
  rw [mem_ascents]
  change FiniteKeyRank.rank (cutKey S) (cutKey_injective S) (FiniteWordAdjacency.left i) <
    FiniteKeyRank.rank (cutKey S) (cutKey_injective S) (FiniteWordAdjacency.right i) ↔ i ∈ S
  rw [FiniteKeyRank.rank_lt_iff]
  have hrev : ¬ Fin.rev (FiniteWordAdjacency.left i) < Fin.rev (FiniteWordAdjacency.right i) := by
    rw [Fin.rev_lt_rev]
    exact not_lt_of_ge (FiniteWordAdjacency.left_lt_right i).le
  simp only [cutKey, Prod.Lex.toLex_lt_toLex, hrev, and_false, or_false]
  exact FundamentalPolynomials.runWord_strict_iff le_rfl S i

theorem fundamental_mul_cuts (R : Type*) [CommRing R] (N : ℕ)
    (S : Finset (Fin (m - 1))) (T : Finset (Fin (n - 1))) :
    FundamentalPolynomials.fundamental R m N S * FundamentalPolynomials.fundamental R n N T =
      ∑ π ∈ shuffles (cutPermutation S) (cutPermutation T),
        FundamentalPolynomials.fundamental R (m + n) N (ascents (Equiv.refl _) π) := by
  simpa only [ascents_cutPermutation] using
    fundamental_mul R N (cutPermutation S) (cutPermutation T)

theorem signedFundamental_mul_cuts (R : Type*) [CommRing R] (rho : R) (N : ℕ)
    (S : Finset (Fin (m - 1))) (T : Finset (Fin (n - 1))) :
    FundamentalPolynomials.signedFundamental R rho m N S *
        FundamentalPolynomials.signedFundamental R rho n N T =
      ∑ π ∈ shuffles (cutPermutation S) (cutPermutation T),
        FundamentalPolynomials.signedFundamental R rho (m + n) N (ascents (Equiv.refl _) π) := by
  simpa only [ascents_cutPermutation] using
    signedFundamental_mul R rho N (cutPermutation S) (cutPermutation T)

noncomputable def shuffleCoefficients (R : Type*) [CommRing R]
    (c : FundamentalPolynomials.Cuts m → R) (d : FundamentalPolynomials.Cuts n → R) :
    FundamentalPolynomials.Cuts (m + n) → R := by
  classical
  exact ∑ S, ∑ T, ∑ π ∈ shuffles (cutPermutation S) (cutPermutation T),
    (c S * d T) • Pi.single (ascents (Equiv.refl _) π) 1

theorem ordinaryRealizeOver_single (R : Type*) [CommRing R] (n N : ℕ)
    (S : FundamentalPolynomials.Cuts n) :
    FundamentalPolynomials.ordinaryRealizeOver R n N (Pi.single S 1) =
      FundamentalPolynomials.fundamental R n N S := by
  classical
  simp [FundamentalPolynomials.ordinaryRealizeOver, Pi.single_apply]

theorem signedRealizeOver_single (R : Type*) [CommRing R] (rho : R) (n N : ℕ)
    (S : FundamentalPolynomials.Cuts n) :
    FundamentalPolynomials.signedRealizeOver R rho n N (Pi.single S 1) =
      FundamentalPolynomials.signedFundamental R rho n N S := by
  classical
  simp [FundamentalPolynomials.signedRealizeOver, Pi.single_apply]

theorem ordinaryRealizeOver_shuffleCoefficients (R : Type*) [CommRing R] (N : ℕ)
    (c : FundamentalPolynomials.Cuts m → R) (d : FundamentalPolynomials.Cuts n → R) :
    FundamentalPolynomials.ordinaryRealizeOver R (m + n) N (shuffleCoefficients R c d) =
      FundamentalPolynomials.ordinaryRealizeOver R m N c *
        FundamentalPolynomials.ordinaryRealizeOver R n N d := by
  classical
  simp only [shuffleCoefficients, map_sum, map_smul, ordinaryRealizeOver_single]
  change _ = (∑ S, c S • FundamentalPolynomials.fundamental R m N S) *
    ∑ T, d T • FundamentalPolynomials.fundamental R n N T
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  rw [smul_mul_smul_comm, fundamental_mul_cuts]
  simp only [Finset.smul_sum]

theorem signedRealizeOver_shuffleCoefficients (R : Type*) [CommRing R] (rho : R) (N : ℕ)
    (c : FundamentalPolynomials.Cuts m → R) (d : FundamentalPolynomials.Cuts n → R) :
    FundamentalPolynomials.signedRealizeOver R rho (m + n) N (shuffleCoefficients R c d) =
      FundamentalPolynomials.signedRealizeOver R rho m N c *
        FundamentalPolynomials.signedRealizeOver R rho n N d := by
  classical
  simp only [shuffleCoefficients, map_sum, map_smul, signedRealizeOver_single]
  change _ = (∑ S, c S • FundamentalPolynomials.signedFundamental R rho m N S) *
    ∑ T, d T • FundamentalPolynomials.signedFundamental R rho n N T
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  rw [smul_mul_smul_comm, signedFundamental_mul_cuts]
  simp only [Finset.smul_sum]

end LeanSF.FundamentalShuffle
