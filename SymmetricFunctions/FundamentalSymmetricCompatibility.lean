module

public import SymmetricFunctions.FundamentalShuffle
public import SymmetricFunctions.PlethysticAlphabet
public import SymmetricFunctions.GradedCoordinates
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Finite cut cancellation identifies the common realization of every symmetric function. -/

@[expose] public section

namespace LeanSF.FundamentalSymmetricCompatibility

open FundamentalWords FundamentalPolynomials FundamentalShuffle SignedAlphabet

theorem alternating_subset_sum_zero {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing A] (f : Finset ι → A) (i : ι)
    (hf : ∀ S, i ∉ S → f (insert i S) = f S) :
    (∑ S : Finset ι, (-1 : A) ^ S.card * f S) = 0 := by
  classical
  have he : (Finset.univ : Finset ι) = insert i (Finset.univ.erase i) :=
    (Finset.insert_erase (Finset.mem_univ i)).symm
  have hpow : (Finset.univ : Finset ι).powerset = Finset.univ := by ext S; simp
  rw [← hpow, he, Finset.sum_powerset_insert (Finset.notMem_erase i _),
    ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro S hS
  have hi : i ∉ S := by
    intro hi
    exact Finset.notMem_erase i _ ((Finset.mem_powerset.mp hS) hi)
  rw [hf S hi, Finset.card_insert_of_notMem hi, pow_succ]
  ring

theorem isSigned_insert_iff {n : ℕ} {α : Type*} [LinearOrder α]
    (S : Finset (Fin (n - 1))) (w : Fin n → Letter α) (i : Fin (n - 1))
    (hne : w (FiniteWordAdjacency.left i) ≠ w (FiniteWordAdjacency.right i)) :
    IsSigned (insert i S) w ↔ IsSigned S w := by
  classical
  have he (j : Fin (n - 1)) (h : w (FiniteWordAdjacency.left j) = w (FiniteWordAdjacency.right j)) :
      j ≠ i := by
    intro hji
    subst j
    exact hne h
  constructor
  · intro h
    exact ⟨h.1, fun j hj => by simpa only [Finset.mem_insert, he j hj, false_or] using h.2 j hj⟩
  · intro h
    exact ⟨h.1, fun j hj => by simpa only [Finset.mem_insert, he j hj, false_or] using h.2 j hj⟩

theorem constant_of_adjacent_eq {n : ℕ} {α : Type*} (hn : 0 < n) (w : Fin n → α)
    (h : ∀ i : Fin (n - 1), w (FiniteWordAdjacency.left i) = w (FiniteWordAdjacency.right i)) :
    ∃ a, w = fun _ => a := by
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨w 0, funext fun i => ?_⟩
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hi := h i
      change w i.castSucc = w i.succ at hi
      exact hi.symm.trans ih

theorem isSigned_const_iff {n : ℕ} {α : Type*} [LinearOrder α]
    (S : Finset (Fin (n - 1))) (a : Letter α) :
    IsSigned S (fun _ : Fin n => a) ↔ S = if (ofLex a).2 then ∅ else Finset.univ := by
  classical
  constructor
  · intro h
    ext i
    cases ha : (ofLex a).2
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_univ, iff_true]
      exact (h.2 i rfl).mp ha
    · simp only [↓reduceIte, Finset.notMem_empty, iff_false]
      exact fun hi => Bool.noConfusion (ha.symm.trans ((h.2 i rfl).mpr hi))
  · intro h
    refine ⟨monotone_const, fun i _ => ?_⟩
    rw [h]
    cases ha : (ofLex a).2 <;> simp [IsNegative, ha]

theorem alternating_weightedFundamental {α A : Type*} [LinearOrder α] [Fintype α]
    [CommRing A] (weight : Letter α → A) (n : ℕ) (hn : 0 < n) :
    (∑ S : Cuts n, (-1 : A) ^ S.card * weightedFundamental weight n S) =
      letI := SignedAlphabet.fintype α
      ∑ a : Letter α, (if (ofLex a).2 then 1 else (-1 : A) ^ (n - 1)) * weight a ^ n := by
  classical
  let _ := SignedAlphabet.fintype α
  simp only [weightedFundamental, Finset.mul_sum]
  rw [Finset.sum_comm]
  let constWord : Letter α → (Fin n → Letter α) := fun a _ => a
  have hinj : Function.Injective constWord := by
    intro a b h
    exact congrFun h ⟨0, hn⟩
  symm
  apply Fintype.sum_of_injective constWord hinj
  · intro w hw
    have hex : ∃ i : Fin (n - 1), w (FiniteWordAdjacency.left i) ≠ w (FiniteWordAdjacency.right i) := by
      by_contra h
      push Not at h
      obtain ⟨a, ha⟩ := constant_of_adjacent_eq hn w h
      exact hw ⟨a, ha.symm⟩
    obtain ⟨i, hi⟩ := hex
    apply alternating_subset_sum_zero _ i
    intro S _
    simp only [isSigned_insert_iff S w i hi]
  · intro a
    change _ = ∑ S : Cuts n, (-1 : A) ^ S.card *
      if IsSigned S (fun _ : Fin n => a) then ∏ _ : Fin n, weight a else 0
    simp only [isSigned_const_iff, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    cases ha : (ofLex a).2 <;> simp

noncomputable def alternatingCoefficients (R : Type*) [CommRing R] (n : ℕ) : Cuts n → R :=
  fun S => (-1 : R) ^ S.card

theorem ordinaryRealizeOver_alternating (R : Type*) [CommRing R] (N n : ℕ) (hn : 0 < n) :
    ordinaryRealizeOver R n N (alternatingCoefficients R n) = MvPolynomial.psum (Fin N) R n := by
  classical
  let _ := SignedAlphabet.fintype (Fin N)
  have h := alternating_weightedFundamental (positiveWeight R (α := Fin N)) n hn
  simp only [weightedFundamental_positive] at h
  change (∑ S : Cuts n, (-1 : R) ^ S.card • fundamental R n N S) = _
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]
  rw [h]
  rw [← (toLex : Fin N × Bool ≃ Letter (Fin N)).sum_comp]
  rw [Fintype.sum_prod_type]
  change (∑ a : Fin N, ∑ b : Bool, _) = ∑ a : Fin N, MvPolynomial.X a ^ n
  apply Finset.sum_congr rfl
  intro a _
  simp [positiveWeight, IsNegative, value, hn.ne']

theorem signedRealizeOver_alternating (R : Type*) [CommRing R] (rho : R) (N n : ℕ) (hn : 0 < n) :
    signedRealizeOver R rho n N (alternatingCoefficients R n) =
      (rho ^ n - 1) • MvPolynomial.psum (Fin N) R n := by
  classical
  let _ := SignedAlphabet.fintype (Fin N)
  have h := alternating_weightedFundamental (SignedAlphabet.weight (α := Fin N) rho) n hn
  simp only [weightedFundamental_signed] at h
  change (∑ S : Cuts n, (-1 : R) ^ S.card • signedFundamental R rho n N S) = _
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one]
  rw [h]
  rw [← (toLex : Fin N × Bool ≃ Letter (Fin N)).sum_comp, Fintype.sum_prod_type]
  simp only [MvPolynomial.psum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hsign : (-1 : MvPolynomial (Fin N) R) ^ (n - 1) * (-1) ^ n = -1 := by
    have hn' : n = (n - 1) + 1 := by omega
    have hp : (-1 : MvPolynomial (Fin N) R) ^ n = (-1) ^ (n - 1) * (-1) := by
      conv_lhs => rw [hn', pow_succ]
    rw [hp, ← mul_assoc, ← mul_pow]
    simp
  simp only [Fintype.sum_bool, SignedAlphabet.weight, ofLex_toLex, Bool.false_eq_true,
    ↓reduceIte, value, one_mul]
  have hx : (-MvPolynomial.X a : MvPolynomial (Fin N) R) ^ n =
      (-1) ^ n * MvPolynomial.X a ^ n := neg_pow _ _
  rw [hx, ← mul_assoc, hsign, mul_pow]
  simp only [map_sub, map_pow, map_one]
  ring

open CoefficientField SymmetricFunction

/-- A single finite cut vector realizes both actual alphabet polynomials. -/
def JointRealization (N n : ℕ)
    (P Q : MvPolynomial (Fin N) RationalFunction) : Prop :=
  ∃ c : Cuts n → RationalFunction, ordinaryRealize N n c = P ∧ signedRealize N n c = Q

theorem joint_zero (N n : ℕ) : JointRealization N n 0 0 :=
  ⟨0, map_zero _, map_zero _⟩

theorem joint_add {N n : ℕ} {P Q P' Q' : MvPolynomial (Fin N) RationalFunction}
    (h : JointRealization N n P Q) (h' : JointRealization N n P' Q') :
    JointRealization N n (P + P') (Q + Q') := by
  obtain ⟨c, hc, hd⟩ := h
  obtain ⟨c', hc', hd'⟩ := h'
  exact ⟨c + c', by rw [map_add, hc, hc'], by rw [map_add, hd, hd']⟩

theorem joint_smul {N n : ℕ} (a : RationalFunction)
    {P Q : MvPolynomial (Fin N) RationalFunction} (h : JointRealization N n P Q) :
    JointRealization N n (a • P) (a • Q) := by
  obtain ⟨c, hc, hd⟩ := h
  exact ⟨a • c, by rw [map_smul, hc], by rw [map_smul, hd]⟩

theorem joint_mul {N n m : ℕ} {P Q P' Q' : MvPolynomial (Fin N) RationalFunction}
    (h : JointRealization N n P Q) (h' : JointRealization N m P' Q') :
    JointRealization N (n + m) (P * P') (Q * Q') := by
  obtain ⟨c, hc, hd⟩ := h
  obtain ⟨c', hc', hd'⟩ := h'
  refine ⟨shuffleCoefficients RationalFunction c c', ?_, ?_⟩
  · change ordinaryRealizeOver RationalFunction (n + m) N _ = _
    rw [ordinaryRealizeOver_shuffleCoefficients]
    exact congrArg₂ (· * ·) hc hc'
  · change signedRealizeOver RationalFunction q (n + m) N _ = _
    rw [signedRealizeOver_shuffleCoefficients]
    exact congrArg₂ (· * ·) hd hd'

theorem fundamental_degree_zero (R : Type*) [CommRing R] (N : ℕ) (S : Cuts 0) :
    fundamental R 0 N S = 1 := by
  classical
  simp [fundamental, IsOrdinary, Monotone]

theorem signedFundamental_degree_zero (R : Type*) [CommRing R] (rho : R)
    (N : ℕ) (S : Cuts 0) : signedFundamental R rho 0 N S = 1 := by
  classical
  let _ := SignedAlphabet.fintype (Fin N)
  simp [signedFundamental, IsSigned, Monotone]

theorem joint_one (N : ℕ) : JointRealization N 0 1 1 := by
  classical
  refine ⟨Pi.single ∅ 1, ?_, ?_⟩
  · exact (ordinaryRealizeOver_single RationalFunction 0 N ∅).trans
      (fundamental_degree_zero RationalFunction N ∅)
  · exact (signedRealizeOver_single RationalFunction q 0 N ∅).trans
      (signedFundamental_degree_zero RationalFunction q N ∅)

theorem joint_pow {N n : ℕ} {P Q : MvPolynomial (Fin N) RationalFunction}
    (h : JointRealization N n P Q) (k : ℕ) :
    JointRealization N (n * k) (P ^ k) (Q ^ k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero, pow_zero] using joint_one N
  | succ k ih => simpa only [Nat.mul_succ, pow_succ] using joint_mul ih h

theorem joint_prod {ι : Type*} {N : ℕ} (s : Finset ι) (d : ι → ℕ)
    (P Q : ι → MvPolynomial (Fin N) RationalFunction)
    (h : ∀ i ∈ s, JointRealization N (d i) (P i) (Q i)) :
    JointRealization N (∑ i ∈ s, d i) (∏ i ∈ s, P i) (∏ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using joint_one N
  | @insert i s hi ih =>
    have hj := joint_mul (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    simpa only [Finset.sum_insert hi, Finset.prod_insert hi] using hj

theorem joint_powerSum (N : ℕ) (k : ℕ+) :
    JointRealization N k
      (specialize RationalFunction N (powerSum RationalFunction k)).val
      (specialize RationalFunction N (qMinusOne (powerSum RationalFunction k))).val := by
  refine ⟨alternatingCoefficients RationalFunction k, ?_, ?_⟩
  · exact (ordinaryRealizeOver_alternating RationalFunction N k k.property).trans
      (specialize_powerSum RationalFunction N k).symm
  · rw [qMinusOne_powerSum, map_smul]
    exact (signedRealizeOver_alternating RationalFunction q N k k.property).trans
      (congrArg (fun p : MvPolynomial (Fin N) RationalFunction => (q ^ (k : ℕ) - 1) • p)
        (specialize_powerSum RationalFunction N k).symm)

theorem joint_specialize_powerCoordinates (N n : ℕ)
    (f : MvPolynomial ℕ+ RationalFunction)
    (hf : f.IsWeightedHomogeneous (fun k : ℕ+ => (k : ℕ)) n) :
    JointRealization N n
      (specialize RationalFunction N (positivePowerSumAlgEquiv RationalFunction f)).val
      (specialize RationalFunction N (qMinusOne
        (positivePowerSumAlgEquiv RationalFunction f))).val := by
  classical
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simpa only [map_zero, ZeroMemClass.coe_zero] using joint_zero N n
  | add p p' hp hp' ih ih' =>
    simpa only [map_add, AddMemClass.coe_add] using joint_add ih ih'
  | monomial s r hs =>
    have hp := joint_prod s.support (fun k : ℕ+ => (k : ℕ) * s k)
      (fun k => ((specialize RationalFunction N (powerSum RationalFunction k)).val) ^ s k)
      (fun k => ((specialize RationalFunction N
        (qMinusOne (powerSum RationalFunction k))).val) ^ s k)
      (fun k _ => joint_pow (joint_powerSum N k) (s k))
    have hd : (∑ k ∈ s.support, (k : ℕ) * s k) = n := by
      simpa only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Nat.mul_comm] using hs
    rw [hd] at hp
    have hm : MvPolynomial.monomial s r =
        r • (∏ k ∈ s.support, (MvPolynomial.X k : MvPolynomial ℕ+ RationalFunction) ^ s k) := by
      rw [MvPolynomial.monomial_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rfl
    simpa only [hm, map_smul, map_prod, map_pow, positivePowerSumAlgEquiv_X,
      Subalgebra.coe_smul, SubmonoidClass.coe_finsetProd, Subalgebra.coe_pow] using joint_smul r hp

/-- Every homogeneous symmetric function has the same ordinary/signed cut vector,
in every finite alphabet, including alphabets smaller than its degree. -/
theorem joint_specialize (N n : ℕ) (f : Symmetric)
    (hf : IsHomogeneous f n) :
    JointRealization N n (specialize RationalFunction N f).val
      (specialize RationalFunction N (qMinusOne f)).val := by
  have h := joint_specialize_powerCoordinates N n
    ((positivePowerSumAlgEquiv RationalFunction).symm f)
    (positivePowerSumAlgEquiv_symm_isHomogeneous RationalFunction hf)
  simpa only [AlgEquiv.apply_symm_apply] using h

end LeanSF.FundamentalSymmetricCompatibility
