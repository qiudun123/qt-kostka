module

public import SymmetricFunctions.DyckPolynomialLowering
public import Mathlib.Algebra.MvPolynomial.Rename
import all Mathlib.RingTheory.OreLocalization.Basic
public import SymmetricFunctions.DyckRankOperator
public import SymmetricFunctions.CompleteAddition

@[expose] public section

/-! The polynomial Demazure--Lusztig operator needed on marked variables. -/


namespace LeanSF.MarkedPolynomial

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

theorem swap_difference_dvd (a b : ι) (F : MvPolynomial ι R) :
    (MvPolynomial.X b - MvPolynomial.X a) ∣
      F - MvPolynomial.rename (Equiv.swap a b) F := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.rename_C, sub_self]
    exact dvd_zero _
  | add F G hF hG =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hF hG
  | mul_X F i hF =>
    have hi : (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial ι R) ∣
        MvPolynomial.X i - MvPolynomial.X (Equiv.swap a b i) := by
      by_cases hia : i = a
      · subst i
        rw [Equiv.swap_apply_left]
        refine ⟨-1, ?_⟩
        ring
      · by_cases hib : i = b
        · subst i
          rw [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hia hib, sub_self]
          exact dvd_zero _
    rw [map_mul, MvPolynomial.rename_X]
    have he : F * MvPolynomial.X i -
        MvPolynomial.rename (Equiv.swap a b) F * MvPolynomial.X (Equiv.swap a b i) =
      (F - MvPolynomial.rename (Equiv.swap a b) F) * MvPolynomial.X i +
        MvPolynomial.rename (Equiv.swap a b) F *
          (MvPolynomial.X i - MvPolynomial.X (Equiv.swap a b i)) := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left hF _) (dvd_mul_of_dvd_right hi _)

noncomputable def differenceQuotient (a b : ι) (F : MvPolynomial ι R) : MvPolynomial ι R :=
  Classical.choose (swap_difference_dvd a b F)

theorem differenceQuotient_spec (a b : ι) (F : MvPolynomial ι R) :
    F - MvPolynomial.rename (Equiv.swap a b) F =
      (MvPolynomial.X b - MvPolynomial.X a) * differenceQuotient a b F :=
  Classical.choose_spec (swap_difference_dvd a b F)

variable [IsDomain R]

omit [DecidableEq ι] in
theorem markDifference_ne_zero {a b : ι} (hab : a ≠ b) :
    (MvPolynomial.X b - MvPolynomial.X a : MvPolynomial ι R) ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  exact hab (MvPolynomial.X_injective h).symm

theorem differenceQuotient_eq_iff {a b : ι} (hab : a ≠ b)
    (F G : MvPolynomial ι R) :
    differenceQuotient a b F = G ↔ F - MvPolynomial.rename (Equiv.swap a b) F =
      (MvPolynomial.X b - MvPolynomial.X a) * G := by
  rw [differenceQuotient_spec]
  constructor
  · intro h
    rw [h]
  · exact mul_left_cancel₀ (markDifference_ne_zero hab)

theorem differenceQuotient_add {a b : ι} (hab : a ≠ b) (F G : MvPolynomial ι R) :
    differenceQuotient a b (F + G) = differenceQuotient a b F + differenceQuotient a b G := by
  apply (differenceQuotient_eq_iff hab _ _).mpr
  rw [map_add, add_sub_add_comm, differenceQuotient_spec, differenceQuotient_spec]
  ring

theorem differenceQuotient_smul {a b : ι} (hab : a ≠ b) (r : R) (F : MvPolynomial ι R) :
    differenceQuotient a b (r • F) = r • differenceQuotient a b F := by
  apply (differenceQuotient_eq_iff hab _ _).mpr
  rw [map_smul, ← smul_sub, differenceQuotient_spec, mul_smul_comm]

noncomputable def dividedDifference {a b : ι} (hab : a ≠ b) :
    MvPolynomial ι R →ₗ[R] MvPolynomial ι R where
  toFun := differenceQuotient a b
  map_add' := differenceQuotient_add hab
  map_smul' := differenceQuotient_smul hab

theorem dividedDifference_spec {a b : ι} (hab : a ≠ b) (F : MvPolynomial ι R) :
    F - MvPolynomial.rename (Equiv.swap a b) F =
      (MvPolynomial.X b - MvPolynomial.X a) * dividedDifference hab F :=
  differenceQuotient_spec a b F

theorem dividedDifference_symmetric {a b : ι} (hab : a ≠ b) (F : MvPolynomial ι R)
    (hF : MvPolynomial.rename (Equiv.swap a b) F = F) :
    dividedDifference hab F = 0 := by
  apply (differenceQuotient_eq_iff hab _ _).mpr
  rw [hF, sub_self, mul_zero]

theorem dividedDifference_mul_symmetric {a b : ι} (hab : a ≠ b)
    (F G : MvPolynomial ι R) (hG : MvPolynomial.rename (Equiv.swap a b) G = G) :
    dividedDifference hab (F * G) = dividedDifference hab F * G := by
  apply (differenceQuotient_eq_iff hab _ _).mpr
  rw [map_mul, hG, ← sub_mul, dividedDifference_spec hab F]
  ring

theorem dividedDifference_X_left {a b : ι} (hab : a ≠ b) :
    dividedDifference (R := R) hab (MvPolynomial.X a) = -1 := by
  apply (differenceQuotient_eq_iff hab _ _).mpr
  rw [MvPolynomial.rename_X, Equiv.swap_apply_left]
  ring

theorem dividedDifference_X_right {a b : ι} (hab : a ≠ b) :
    dividedDifference (R := R) hab (MvPolynomial.X b) = 1 := by
  apply (differenceQuotient_eq_iff hab _ _).mpr
  rw [MvPolynomial.rename_X, Equiv.swap_apply_right, mul_one]

noncomputable def hecke {a b : ι} (hab : a ≠ b) (u : R) :
    MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  (MvPolynomial.rename (Equiv.swap a b)).toLinearMap +
    (u - 1) • (LinearMap.mulLeft R (MvPolynomial.X a)).comp (dividedDifference hab)

theorem hecke_apply {a b : ι} (hab : a ≠ b) (u : R) (F : MvPolynomial ι R) :
    hecke hab u F = MvPolynomial.rename (Equiv.swap a b) F +
      (u - 1) • (MvPolynomial.X a * dividedDifference hab F) := rfl

theorem hecke_symmetric {a b : ι} (hab : a ≠ b) (u : R) (F : MvPolynomial ι R)
    (hF : MvPolynomial.rename (Equiv.swap a b) F = F) : hecke hab u F = F := by
  rw [hecke_apply, hF, dividedDifference_symmetric hab F hF, mul_zero, smul_zero, add_zero]

theorem hecke_X_right_mul_symmetric {a b : ι} (hab : a ≠ b) (u : R)
    (F : MvPolynomial ι R) (hF : MvPolynomial.rename (Equiv.swap a b) F = F) :
    hecke hab u (MvPolynomial.X b * F) = u • (MvPolynomial.X a * F) := by
  rw [hecke_apply, map_mul, MvPolynomial.rename_X, Equiv.swap_apply_right, hF,
    dividedDifference_mul_symmetric hab _ _ hF, dividedDifference_X_right, one_mul,
    sub_smul, one_smul]
  abel

theorem hecke_X_left_mul_symmetric {a b : ι} (hab : a ≠ b) (u : R)
    (F : MvPolynomial ι R) (hF : MvPolynomial.rename (Equiv.swap a b) F = F) :
    hecke hab u (MvPolynomial.X a * F) =
      MvPolynomial.X b * F - (u - 1) • (MvPolynomial.X a * F) := by
  rw [hecke_apply, map_mul, MvPolynomial.rename_X, Equiv.swap_apply_left, hF,
    dividedDifference_mul_symmetric hab _ _ hF, dividedDifference_X_left, neg_one_mul,
    mul_neg, smul_neg, sub_eq_add_neg]
  simp only [sub_eq_add_neg]

omit [IsDomain R] in
theorem rename_swap_twice (a b : ι) (F : MvPolynomial ι R) :
    MvPolynomial.rename (Equiv.swap a b) (MvPolynomial.rename (Equiv.swap a b) F) = F := by
  have he : (Equiv.swap a b).symm = Equiv.swap a b := rfl
  simpa only [MvPolynomial.renameEquiv_symm, he,
    MvPolynomial.renameEquiv_apply] using
      (MvPolynomial.renameEquiv R (Equiv.swap a b)).symm_apply_apply F

theorem dividedDifference_swap {a b : ι} (hab : a ≠ b) (F : MvPolynomial ι R) :
    dividedDifference hab (MvPolynomial.rename (Equiv.swap a b) F) = -dividedDifference hab F := by
  apply (differenceQuotient_eq_iff hab _ _).mpr
  rw [rename_swap_twice]
  have hs := dividedDifference_spec hab F
  change MvPolynomial.rename (Equiv.swap a b) F - F =
    (MvPolynomial.X b - MvPolynomial.X a) * -dividedDifference hab F
  linear_combination -hs

theorem dividedDifference_rename {a b : ι} (hab : a ≠ b) (F : MvPolynomial ι R) :
    MvPolynomial.rename (Equiv.swap a b) (dividedDifference hab F) = dividedDifference hab F := by
  apply mul_left_cancel₀ (markDifference_ne_zero hab)
  have h := congrArg (MvPolynomial.rename (Equiv.swap a b)) (dividedDifference_spec hab F)
  rw [map_sub, rename_swap_twice, map_mul, map_sub, MvPolynomial.rename_X,
    MvPolynomial.rename_X, Equiv.swap_apply_right, Equiv.swap_apply_left] at h
  calc
    (MvPolynomial.X b - MvPolynomial.X a) *
        MvPolynomial.rename (Equiv.swap a b) (dividedDifference hab F) =
      F - MvPolynomial.rename (Equiv.swap a b) F := by linear_combination h
    _ = (MvPolynomial.X b - MvPolynomial.X a) * dividedDifference hab F :=
      dividedDifference_spec hab F

theorem hecke_quadratic {a b : ι} (hab : a ≠ b) (u : R) (F : MvPolynomial ι R) :
    hecke hab u (hecke hab u F) = u • F - (u - 1) • hecke hab u F := by
  calc
    hecke hab u (hecke hab u F) =
        hecke hab u (MvPolynomial.rename (Equiv.swap a b) F) +
          (u - 1) • hecke hab u (MvPolynomial.X a * dividedDifference hab F) := by
      rw [hecke_apply hab u F, map_add, map_smul]
    _ = (F + (u - 1) • (MvPolynomial.X a * -dividedDifference hab F)) +
        (u - 1) • (MvPolynomial.X b * dividedDifference hab F -
          (u - 1) • (MvPolynomial.X a * dividedDifference hab F)) := by
      rw [hecke_apply hab u (MvPolynomial.rename (Equiv.swap a b) F), rename_swap_twice,
        dividedDifference_swap, hecke_X_left_mul_symmetric hab u _ (dividedDifference_rename hab F)]
    _ = u • F - (u - 1) • hecke hab u F := by
      rw [hecke_apply]
      have hs := dividedDifference_spec hab F
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_one]
      linear_combination -(MvPolynomial.C u - 1) * hs

noncomputable def heckeInverse {a b : ι} (hab : a ≠ b) (u : Rˣ) :
    MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  (↑u⁻¹ : R) • (hecke hab (u : R) + ((u : R) - 1) • LinearMap.id)

theorem heckeInverse_apply {a b : ι} (hab : a ≠ b) (u : Rˣ) (F : MvPolynomial ι R) :
    heckeInverse hab u F = (↑u⁻¹ : R) • (hecke hab (u : R) F + ((u : R) - 1) • F) := rfl

theorem heckeInverse_hecke {a b : ι} (hab : a ≠ b) (u : Rˣ) (F : MvPolynomial ι R) :
    heckeInverse hab u (hecke hab (u : R) F) = F := by
  rw [heckeInverse_apply, hecke_quadratic, sub_add_cancel, smul_smul,
    Units.inv_mul, one_smul]

theorem hecke_heckeInverse {a b : ι} (hab : a ≠ b) (u : Rˣ) (F : MvPolynomial ι R) :
    hecke hab (u : R) (heckeInverse hab u F) = F := by
  rw [heckeInverse_apply, map_smul, map_add, map_smul, hecke_quadratic,
    sub_add_cancel, smul_smul, Units.inv_mul, one_smul]

theorem heckeInverse_symmetric {a b : ι} (hab : a ≠ b) (u : Rˣ) (F : MvPolynomial ι R)
    (hF : MvPolynomial.rename (Equiv.swap a b) F = F) : heckeInverse hab u F = F := by
  rw [heckeInverse_apply, hecke_symmetric hab (u : R) F hF, sub_smul, one_smul]
  have h : F + ((u : R) • F - F) = (u : R) • F := by abel
  rw [h, smul_smul, Units.inv_mul, one_smul]

theorem heckeInverse_X_left_mul_symmetric {a b : ι} (hab : a ≠ b) (u : Rˣ)
    (F : MvPolynomial ι R) (hF : MvPolynomial.rename (Equiv.swap a b) F = F) :
    heckeInverse hab u (MvPolynomial.X a * F) = (↑u⁻¹ : R) • (MvPolynomial.X b * F) := by
  rw [heckeInverse_apply, hecke_X_left_mul_symmetric hab (u : R) F hF, sub_add_cancel]

theorem hecke_numerator {a b : ι} (hab : a ≠ b) (u : R) (F : MvPolynomial ι R) :
    (MvPolynomial.X b - MvPolynomial.X a) * hecke hab u F =
      (u - 1) • (MvPolynomial.X a * F) +
        (MvPolynomial.X b - u • MvPolynomial.X a) *
          MvPolynomial.rename (Equiv.swap a b) F := by
  rw [hecke_apply]
  have hs := dividedDifference_spec hab F
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_sub, map_one]
  linear_combination -(MvPolynomial.C u - 1) * MvPolynomial.X a * hs

end LeanSF.MarkedPolynomial

namespace LeanSF.CoefficientField.DyckPolynomial

noncomputable def markedParameterUnit : Symmetricˣ :=
  Units.map (algebraMap RationalFunction Symmetric).toMonoidHom
    (Units.mk0 q (parameter_ne_zero 0))

@[simp] theorem markedParameterUnit_val :
    (markedParameterUnit : Symmetric) = algebraMap RationalFunction Symmetric q := rfl

@[simp] theorem markedParameterUnit_inv_val :
    (↑markedParameterUnit⁻¹ : Symmetric) = algebraMap RationalFunction Symmetric q⁻¹ := rfl

noncomputable def markedHecke {j : ℕ} {a b : Fin j} (hab : a ≠ b) :
    Level j →ₗ[RationalFunction] Level j :=
  (MarkedPolynomial.hecke hab (markedParameterUnit : Symmetric)).restrictScalars RationalFunction

noncomputable def markedHeckeInverse {j : ℕ} {a b : Fin j} (hab : a ≠ b) :
    Level j →ₗ[RationalFunction] Level j :=
  (MarkedPolynomial.heckeInverse hab markedParameterUnit).restrictScalars RationalFunction

theorem markedHecke_quadratic {j : ℕ} {a b : Fin j} (hab : a ≠ b) (F : Level j) :
    markedHecke hab (markedHecke hab F) = q • F - (q - 1) • markedHecke hab F := by
  have h := MarkedPolynomial.hecke_quadratic hab (markedParameterUnit : Symmetric) F
  rw [markedParameterUnit_val, ← map_one (algebraMap RationalFunction Symmetric),
    ← map_sub, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul] at h
  exact h

theorem markedHeckeInverse_markedHecke {j : ℕ} {a b : Fin j} (hab : a ≠ b) (F : Level j) :
    markedHeckeInverse hab (markedHecke hab F) = F :=
  MarkedPolynomial.heckeInverse_hecke hab markedParameterUnit F

theorem markedHecke_markedHeckeInverse {j : ℕ} {a b : Fin j} (hab : a ≠ b) (F : Level j) :
    markedHecke hab (markedHeckeInverse hab F) = F :=
  MarkedPolynomial.hecke_heckeInverse hab markedParameterUnit F

theorem markedHecke_symmetric {j : ℕ} {a b : Fin j} (hab : a ≠ b) (F : Level j)
    (hF : MvPolynomial.rename (Equiv.swap a b) F = F) : markedHecke hab F = F :=
  MarkedPolynomial.hecke_symmetric hab (markedParameterUnit : Symmetric) F hF

theorem markedHeckeInverse_symmetric {j : ℕ} {a b : Fin j} (hab : a ≠ b) (F : Level j)
    (hF : MvPolynomial.rename (Equiv.swap a b) F = F) : markedHeckeInverse hab F = F :=
  MarkedPolynomial.heckeInverse_symmetric hab markedParameterUnit F hF

theorem markedHecke_X_right_mul_symmetric {j : ℕ} {a b : Fin j} (hab : a ≠ b) (F : Level j)
    (hF : MvPolynomial.rename (Equiv.swap a b) F = F) :
    markedHecke hab (MvPolynomial.X b * F) = q • (MvPolynomial.X a * F) := by
  have h := MarkedPolynomial.hecke_X_right_mul_symmetric hab (markedParameterUnit : Symmetric) F hF
  rw [markedParameterUnit_val, IsScalarTower.algebraMap_smul] at h
  exact h

theorem markedHeckeInverse_X_left_mul_symmetric {j : ℕ} {a b : Fin j} (hab : a ≠ b) (F : Level j)
    (hF : MvPolynomial.rename (Equiv.swap a b) F = F) :
    markedHeckeInverse hab (MvPolynomial.X a * F) = q⁻¹ • (MvPolynomial.X b * F) := by
  have h := MarkedPolynomial.heckeInverse_X_left_mul_symmetric hab markedParameterUnit F hF
  rw [markedParameterUnit_inv_val, IsScalarTower.algebraMap_smul] at h
  exact h

theorem markedHecke_numerator {j : ℕ} {a b : Fin j} (hab : a ≠ b) (F : Level j) :
    (MvPolynomial.X b - MvPolynomial.X a) * markedHecke hab F =
      (q - 1) • (MvPolynomial.X a * F) +
        (MvPolynomial.X b - q • MvPolynomial.X a) *
          MvPolynomial.rename (Equiv.swap a b) F := by
  have h := MarkedPolynomial.hecke_numerator hab (markedParameterUnit : Symmetric) F
  rw [markedParameterUnit_val, ← map_one (algebraMap RationalFunction Symmetric),
    ← map_sub, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul] at h
  exact h

noncomputable def inverseHeckePrefix (j : ℕ) :
    (k : ℕ) → (hk : k < j) → Level j →ₗ[RationalFunction] Level j
  | 0, _ => LinearMap.id
  | k + 1, hk =>
      (markedHeckeInverse (a := ⟨k, by omega⟩) (b := ⟨k + 1, hk⟩)
        (by intro h; have hv : k = k + 1 := congrArg (fun i : Fin j => i.val) h; omega)).comp
          (inverseHeckePrefix j k (by omega))

theorem inverseHeckePrefix_symmetric (j k : ℕ) (hk : k < j) (F : Level j)
    (hF : ∀ e : Equiv.Perm (Fin j), MvPolynomial.rename e F = F) :
    inverseHeckePrefix j k hk F = F := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [inverseHeckePrefix, LinearMap.comp_apply, ih]
    apply markedHeckeInverse_symmetric
    exact hF _

theorem inverseHeckePrefix_X_zero_mul_symmetric (j k : ℕ) (hk : k < j) (F : Level j)
    (hF : ∀ e : Equiv.Perm (Fin j), MvPolynomial.rename e F = F) :
    inverseHeckePrefix j k hk (MvPolynomial.X (⟨0, by omega⟩ : Fin j) * F) =
      (q⁻¹) ^ k • (MvPolynomial.X (⟨k, hk⟩ : Fin j) * F) := by
  induction k with
  | zero => simp only [inverseHeckePrefix, LinearMap.id_apply, pow_zero, one_smul]
  | succ k ih =>
    rw [inverseHeckePrefix, LinearMap.comp_apply, ih, map_smul]
    rw [markedHeckeInverse_X_left_mul_symmetric _ F (hF _), smul_smul, ← pow_succ]

noncomputable def inverseHeckeWord (j : ℕ) : Level (j + 1) →ₗ[RationalFunction] Level (j + 1) :=
  inverseHeckePrefix (j + 1) j (Nat.lt_succ_self j)

theorem inverseHeckeWord_symmetric (j : ℕ) (F : Level (j + 1))
    (hF : ∀ e : Equiv.Perm (Fin (j + 1)), MvPolynomial.rename e F = F) :
    inverseHeckeWord j F = F := inverseHeckePrefix_symmetric (j + 1) j _ F hF

theorem inverseHeckeWord_X_zero_mul_symmetric (j : ℕ) (F : Level (j + 1))
    (hF : ∀ e : Equiv.Perm (Fin (j + 1)), MvPolynomial.rename e F = F) :
    inverseHeckeWord j (MvPolynomial.X 0 * F) =
      (q⁻¹) ^ j • (MvPolynomial.X (Fin.last j) * F) :=
  inverseHeckePrefix_X_zero_mul_symmetric (j + 1) j _ F hF

theorem markedProduct_rename (j : ℕ) (e : Equiv.Perm (Fin j)) :
    MvPolynomial.rename e (∏ i : Fin j, (MvPolynomial.X i : Level j)) =
      ∏ i : Fin j, (MvPolynomial.X i : Level j) := by
  classical
  rw [map_prod]
  simp only [MvPolynomial.rename_X]
  exact Equiv.prod_comp e (fun i : Fin j => (MvPolynomial.X i : Level j))

theorem markedProduct_mul_rename (j : ℕ) (F : Level j)
    (hF : ∀ e : Equiv.Perm (Fin j), MvPolynomial.rename e F = F)
    (e : Equiv.Perm (Fin j)) :
    MvPolynomial.rename e ((∏ i : Fin j, MvPolynomial.X i) * F) =
      (∏ i : Fin j, MvPolynomial.X i) * F := by
  rw [map_mul, markedProduct_rename, hF]

end LeanSF.CoefficientField.DyckPolynomial

/-! The actual exterior-kernel shift behind the rank commutator. -/


namespace LeanSF

theorem polynomialCoefficientContract_mul_weight (R A : Type*) [CommSemiring R] [CommSemiring A]
    [Algebra R A] (a : A) (c : ℕ → A) (P : Polynomial A) :
    polynomialCoefficientContract R A (fun r => a * c r) P =
      a * polynomialCoefficientContract R A c P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ, mul_add]
  | monomial r b => simp only [polynomialCoefficientContract_monomial, mul_assoc]

end LeanSF

namespace LeanSF.SymmetricFunction

theorem vertexExteriorSeries_powerEvaluationSum (R A : Type*) [CommRing R] [Algebra ℚ R]
    [CommRing A] [Algebra R A] [Algebra ℚ A] (φ ψ : SymmetricFunction R →ₐ[R] A) :
    PowerSeries.map (powerEvaluationSum R A φ ψ).toRingHom (vertexExteriorSeries R) =
      PowerSeries.map φ.toRingHom (vertexExteriorSeries R) *
        PowerSeries.map ψ.toRingHom (vertexExteriorSeries R) := by
  have hmul : vertexExteriorSeries R * completeSeries R = 1 := by
    rw [vertexExteriorSeries_eq_rescale]
    exact elementarySeries_completeSeries R
  have hφ := congrArg (PowerSeries.map φ.toRingHom) hmul
  have hψ := congrArg (PowerSeries.map ψ.toRingHom) hmul
  have hsum := congrArg (PowerSeries.map (powerEvaluationSum R A φ ψ).toRingHom) hmul
  simp only [map_mul, map_one] at hφ hψ hsum
  rw [completeSeries_powerEvaluationSum] at hsum
  have hright : (PowerSeries.map φ.toRingHom (completeSeries R) *
        PowerSeries.map ψ.toRingHom (completeSeries R)) *
      (PowerSeries.map φ.toRingHom (vertexExteriorSeries R) *
        PowerSeries.map ψ.toRingHom (vertexExteriorSeries R)) = 1 := by
    calc
      _ = (PowerSeries.map φ.toRingHom (vertexExteriorSeries R) *
            PowerSeries.map φ.toRingHom (completeSeries R)) *
          (PowerSeries.map ψ.toRingHom (vertexExteriorSeries R) *
            PowerSeries.map ψ.toRingHom (completeSeries R)) := by ring
      _ = 1 := by rw [hφ, hψ, one_mul]
  calc
    _ = PowerSeries.map (powerEvaluationSum R A φ ψ).toRingHom (vertexExteriorSeries R) *
        ((PowerSeries.map φ.toRingHom (completeSeries R) *
            PowerSeries.map ψ.toRingHom (completeSeries R)) *
          (PowerSeries.map φ.toRingHom (vertexExteriorSeries R) *
            PowerSeries.map ψ.toRingHom (vertexExteriorSeries R))) := by rw [hright, mul_one]
    _ = _ := by rw [← mul_assoc, hsum, one_mul]

end LeanSF.SymmetricFunction

namespace LeanSF.FiniteKernel

theorem kernel_ratio_difference {A : Type*} [CommRing A] (K : PowerSeries A) (a b : A) :
    K * ((1 - PowerSeries.C (b * a) * PowerSeries.X) *
      (geometricUnit a : PowerSeries A)) - K =
    PowerSeries.C ((1 - b) * a) * PowerSeries.X *
      (K * (geometricUnit a : PowerSeries A)) := by
  have hu := geometric_factor_mul a
  simp only [map_mul, map_sub, map_one]
  linear_combination K * hu

end LeanSF.FiniteKernel

namespace LeanSF.CoefficientField.DyckPolynomial

open SymmetricFunction FiniteKernel

noncomputable def levelCoefficientInclusion (j : ℕ) :
    Symmetric →ₐ[RationalFunction] Level j :=
  IsScalarTower.toAlgHom RationalFunction Symmetric (Level j)

@[simp] theorem levelCoefficientInclusion_apply (j : ℕ) (f : Symmetric) :
    levelCoefficientInclusion j f = MvPolynomial.C f := rfl

theorem addMarked_eq_powerEvaluationSum (j : ℕ) :
    addMarked j = powerEvaluationSum RationalFunction (Level (j + 1))
      (levelCoefficientInclusion (j + 1))
      (virtualAlphabetEvaluation RationalFunction (Level (j + 1)) q
        (Finset.univ : Finset (Fin 1))
        (fun _ => algebraMap RationalFunction (Level (j + 1)) t * MvPolynomial.X 0)) := by
  apply power_algHom_ext
  intro k
  rw [addMarked_powerSum, powerEvaluationSum_powerSum, virtualAlphabetEvaluation_powerSum]
  simp only [Fin.sum_univ_one, mul_pow]
  change MvPolynomial.C (powerSum RationalFunction k) +
      ((q ^ (k : ℕ) - 1) * t ^ (k : ℕ)) • (MvPolynomial.X 0 ^ (k : ℕ)) =
    MvPolynomial.C (powerSum RationalFunction k) +
      (q ^ (k : ℕ) - 1) •
        ((algebraMap RationalFunction (Level (j + 1)) t) ^ (k : ℕ) *
          MvPolynomial.X 0 ^ (k : ℕ))
  simp only [Algebra.smul_def, map_mul, map_pow]
  ring

theorem map_addMarked_vertexExterior (j : ℕ) :
    PowerSeries.map (addMarked j).toRingHom (vertexExteriorSeries RationalFunction) =
      PowerSeries.map (MvPolynomial.C : Symmetric →+* Level (j + 1))
        (vertexExteriorSeries RationalFunction) *
      ((1 - PowerSeries.C (algebraMap RationalFunction (Level (j + 1)) q *
        (algebraMap RationalFunction (Level (j + 1)) t * MvPolynomial.X 0)) * PowerSeries.X) *
      (geometricUnit (algebraMap RationalFunction (Level (j + 1)) t * MvPolynomial.X 0) :
        PowerSeries (Level (j + 1)))) := by
  rw [addMarked_eq_powerEvaluationSum, vertexExteriorSeries_powerEvaluationSum,
    map_virtualAlphabetEvaluation_vertexExteriorSeries]
  simp only [geometricRatio, geometricFactors, geometricProductInverse,
    Fin.prod_univ_one]
  rfl

theorem map_addMarked_vertexExterior_sub (j : ℕ) :
    PowerSeries.map (addMarked j).toRingHom (vertexExteriorSeries RationalFunction) -
      PowerSeries.map (MvPolynomial.C : Symmetric →+* Level (j + 1))
        (vertexExteriorSeries RationalFunction) =
      PowerSeries.C (((1 - q) * t) • (MvPolynomial.X 0 : Level (j + 1))) *
        PowerSeries.X * rankKernel j := by
  rw [map_addMarked_vertexExterior, rankKernel]
  have h := kernel_ratio_difference
    (PowerSeries.map (MvPolynomial.C : Symmetric →+* Level (j + 1))
      (vertexExteriorSeries RationalFunction))
    (algebraMap RationalFunction (Level (j + 1)) t * MvPolynomial.X 0)
    (algebraMap RationalFunction (Level (j + 1)) q)
  have hc : (1 - algebraMap RationalFunction (Level (j + 1)) q) *
      (algebraMap RationalFunction (Level (j + 1)) t * MvPolynomial.X 0) =
        ((1 - q) * t) • (MvPolynomial.X 0 : Level (j + 1)) := by
    simp only [Algebra.smul_def, map_mul, map_sub, map_one]
    ring
  rw [hc] at h
  exact h

noncomputable def lowerCoefficientTranslation (j : ℕ) :
    Symmetric →ₐ[RationalFunction] Polynomial (Level j) :=
  (Polynomial.mapAlgHom (levelCoefficientInclusion j)).comp (addOneMinusParameterAlphabet 0)

noncomputable def lowerVariable (j : ℕ) : Fin (j + 1) → Polynomial (Level j) :=
  Fin.lastCases Polynomial.X (fun i : Fin j => Polynomial.C (MvPolynomial.X i))

noncomputable def lowerTranslation (j : ℕ) :
    Level (j + 1) →ₐ[RationalFunction] Polynomial (Level j) := by
  refine { MvPolynomial.eval₂Hom (lowerCoefficientTranslation j).toRingHom (lowerVariable j)
    with commutes' := ?_ }
  intro r
  change MvPolynomial.eval₂ (lowerCoefficientTranslation j).toRingHom (lowerVariable j)
    (MvPolynomial.C (MvPolynomial.C r)) = _
  rw [MvPolynomial.eval₂_C]
  exact (lowerCoefficientTranslation j).commutes r

@[simp] theorem lowerTranslation_C (j : ℕ) (f : Symmetric) :
    lowerTranslation j (MvPolynomial.C f) = lowerCoefficientTranslation j f :=
  MvPolynomial.eval₂_C _ _ f

@[simp] theorem lowerTranslation_X (j : ℕ) (i : Fin (j + 1)) :
    lowerTranslation j (MvPolynomial.X i) = lowerVariable j i :=
  MvPolynomial.eval₂_X _ _ i

@[simp] theorem rankTranslation_C_apply (j : ℕ) (f : Symmetric) :
    rankTranslation j (MvPolynomial.C f) = rankCoefficientTranslation j f :=
  MvPolynomial.eval₂_C _ _ f

@[simp] theorem rankTranslation_X_apply (j : ℕ) (i : Fin (j + 1)) :
    rankTranslation j (MvPolynomial.X i) = rankVariable j i :=
  MvPolynomial.eval₂_X _ _ i

theorem monomial_one_eq_prod {j : ℕ} (d : Fin j →₀ ℕ) :
    MvPolynomial.monomial d (1 : Symmetric) = ∏ i : Fin j, MvPolynomial.X i ^ d i := by
  classical
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  exact Finsupp.prod_fintype d (fun i n => MvPolynomial.X i ^ n) (fun _ => pow_zero _)

theorem lowerTranslation_monomial {j : ℕ} (d : Fin (j + 1) →₀ ℕ) (f : Symmetric) :
    lowerTranslation j (MvPolynomial.monomial d f) =
      (lowerCoefficientTranslation j f *
        Polynomial.C (MvPolynomial.monomial (initialExponent d) 1)) *
          Polynomial.X ^ d (Fin.last j) := by
  classical
  change MvPolynomial.eval₂ (lowerCoefficientTranslation j).toRingHom (lowerVariable j)
    (MvPolynomial.monomial d f) = _
  rw [MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_fintype d (fun i n => lowerVariable j i ^ n) (fun _ => pow_zero _),
    Fin.prod_univ_castSucc, monomial_one_eq_prod]
  simp only [lowerVariable, Fin.lastCases_castSucc, Fin.lastCases_last,
    ← map_pow, ← map_prod, initialExponent_apply]
  change lowerCoefficientTranslation j f *
      (Polynomial.C (∏ x : Fin j, MvPolynomial.X x ^ d x.castSucc) *
        Polynomial.X ^ d (Fin.last j)) = _
  exact (mul_assoc _ _ _).symm

theorem lower_eq_contract (j : ℕ) (F : Level (j + 1)) :
    lower j F = polynomialCoefficientContract RationalFunction (Level j)
      (fun r => MvPolynomial.C (signedElementaryInt RationalFunction (r : ℤ)))
        (lowerTranslation j F) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add F G hF hG => simp only [map_add, hF, hG]
  | monomial d f =>
    rw [lower_monomial, lowerTranslation_monomial, polynomialCoefficientContract_mul_X_pow,
      polynomialCoefficientContract_mul_C]
    have hm := polynomialCoefficientContract_map RationalFunction Symmetric (Level j)
      (levelCoefficientInclusion j)
      (fun r => signedElementaryInt RationalFunction ((d (Fin.last j) : ℤ) + r))
      (addOneMinusParameterAlphabet 0 f)
    change MvPolynomial.C (parameterD 0 (d (Fin.last j) : ℤ) f) =
      polynomialCoefficientContract RationalFunction (Level j)
        (fun r => MvPolynomial.C
          (signedElementaryInt RationalFunction ((d (Fin.last j) : ℤ) + r)))
        (lowerCoefficientTranslation j f) at hm
    have hc : (fun r : ℕ => (MvPolynomial.C
        (signedElementaryInt RationalFunction ((r + d (Fin.last j) : ℕ) : ℤ)) : Level j)) =
      (fun r : ℕ => (MvPolynomial.C
        (signedElementaryInt RationalFunction ((d (Fin.last j) : ℤ) + r)) : Level j)) := by
      funext r
      congr 2
      omega
    rw [hc, ← hm, MvPolynomial.C_apply, MvPolynomial.monomial_mul_monomial,
      zero_add, mul_one]

theorem map_raiseStar_lowerTranslation (j : ℕ) :
    (Polynomial.mapAlgHom (raiseStar j)).comp (lowerTranslation j) = rankTranslation j := by
  apply MvPolynomial.algHom_ext'
  · apply AlgHom.ext
    intro f
    simp only [AlgHom.comp_apply]
    change Polynomial.mapAlgHom (raiseStar j) (lowerTranslation j (MvPolynomial.C f)) =
      rankTranslation j (MvPolynomial.C f)
    rw [lowerTranslation_C, rankTranslation_C_apply]
    apply Polynomial.ext
    intro r
    simp only [lowerCoefficientTranslation, rankCoefficientTranslation, AlgHom.comp_apply,
      Polynomial.coeff_mapAlgHom_apply]
    exact raiseStar_C j _
  · intro i
    simp only [AlgHom.comp_apply, lowerTranslation_X, rankTranslation_X_apply]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [lowerVariable, rankVariable, Fin.lastCases_last,
        Polynomial.coe_mapAlgHom, Polynomial.map_X]
    · simp only [lowerVariable, rankVariable, Fin.lastCases_castSucc,
        Polynomial.coe_mapAlgHom, Polynomial.map_C, AlgHom.coe_toRingHom, raiseStar_X]

theorem lowerTranslation_raiseStar (j : ℕ) :
    (lowerTranslation (j + 1)).comp (raiseStar (j + 1)) = rankTranslation j := by
  apply MvPolynomial.algHom_ext'
  · apply power_algHom_ext
    intro k
    simp only [AlgHom.comp_apply]
    change lowerTranslation (j + 1) (raiseStar (j + 1) (MvPolynomial.C (powerSum RationalFunction k))) =
      rankTranslation j (MvPolynomial.C (powerSum RationalFunction k))
    rw [raiseStar_C, rankTranslation_C_apply]
    rw [addMarked_powerSum, map_add, map_smul, map_pow, lowerTranslation_C, lowerTranslation_X]
    have hzero : (0 : Fin (j + 1 + 1)) = (0 : Fin (j + 1)).castSucc := rfl
    rw [hzero]
    simp only [lowerVariable, Fin.lastCases_castSucc]
    simp only [lowerCoefficientTranslation, rankCoefficientTranslation, AlgHom.comp_apply,
      addOneMinusParameterAlphabet_powerSum, map_add, map_smul, map_pow,
      Polynomial.coe_mapAlgHom, Polynomial.map_C, Polynomial.map_X, AlgHom.coe_toRingHom,
      levelCoefficientInclusion_apply, addMarked_powerSum]
    simp only [Algebra.smul_def, Polynomial.algebraMap_apply, map_mul, map_pow]
    ring
  · intro i
    simp only [AlgHom.comp_apply, raiseStar_X, lowerTranslation_X, rankTranslation_X_apply]
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change lowerVariable (j + 1) (Fin.last (j + 1)) = rankVariable j (Fin.last j)
      simp only [lowerVariable, rankVariable, Fin.lastCases_last]
    · rw [Fin.succ_castSucc]
      simp only [lowerVariable, rankVariable, Fin.lastCases_castSucc]

noncomputable def raiseLowerCommutator (j : ℕ) (F : Level (j + 1)) : Level (j + 1) :=
  raiseStar j (lower j F) - lower (j + 1) (raiseStar (j + 1) F)

theorem level_sub_mul {j : ℕ} (F G H : Level j) :
    (F - G) * H = F * H - G * H := by
  classical
  apply MvPolynomial.ext
  intro d
  simp only [MvPolynomial.coeff_mul, MvPolynomial.coeff_sub]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  exact sub_mul _ _ _

theorem raiseLowerCommutator_contract (j : ℕ) (F : Level (j + 1)) :
    raiseLowerCommutator j F =
      polynomialCoefficientContract RationalFunction (Level (j + 1))
        (fun r => addMarked j (signedElementaryInt RationalFunction (r : ℤ)) -
          MvPolynomial.C (signedElementaryInt RationalFunction (r : ℤ)))
        (rankTranslation j F) := by
  change raiseStar j (lower j F) - lower (j + 1) (raiseStar (j + 1) F) = _
  rw [lower_eq_contract j F, polynomialCoefficientContract_map,
    lower_eq_contract (j + 1) (raiseStar (j + 1) F)]
  have hA := DFunLike.congr_fun (map_raiseStar_lowerTranslation j) F
  have hB := DFunLike.congr_fun (lowerTranslation_raiseStar j) F
  simp only [AlgHom.comp_apply] at hA hB
  rw [hA, hB]
  simp only [raiseStar_C]
  simp only [polynomialCoefficientContract_eq_sum]
  apply MvPolynomial.ext
  intro d
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  exact congrArg (fun P : Level (j + 1) => P.coeff d) (level_sub_mul _ _ _).symm

theorem shiftedExteriorCoeff_difference (j r : ℕ) :
    addMarked j (signedElementaryInt RationalFunction ((r + 1 : ℕ) : ℤ)) -
      MvPolynomial.C (signedElementaryInt RationalFunction ((r + 1 : ℕ) : ℤ)) =
    (((1 - q) * t) • (MvPolynomial.X 0 : Level (j + 1))) *
      PowerSeries.coeff r (rankKernel j) := by
  have h := congrArg (PowerSeries.coeff (r + 1)) (map_addMarked_vertexExterior_sub j)
  simp only [map_sub, PowerSeries.coeff_map, vertexExteriorSeries, PowerSeries.coeff_mk,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at h
  simpa only [signedElementaryInt_natCast, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h

theorem rankTranslation_marked_product (j : ℕ) (F : Level (j + 1)) :
    rankTranslation j ((∏ i : Fin (j + 1), MvPolynomial.X i) * F) =
      (rankTranslation j F * Polynomial.C (∏ i : Fin j, MvPolynomial.X i.succ)) * Polynomial.X := by
  classical
  rw [map_mul, map_prod, Fin.prod_univ_castSucc]
  simp only [rankTranslation_X_apply, rankVariable, Fin.lastCases_castSucc,
    Fin.lastCases_last, ← map_prod]
  ring

theorem raiseLowerCommutator_marked_product (j : ℕ) (F : Level (j + 1)) :
    raiseLowerCommutator j ((∏ i : Fin (j + 1), MvPolynomial.X i) * F) =
      ((1 - q) * t) • ((∏ i : Fin (j + 1), MvPolynomial.X i) * rankAction j F) := by
  rw [raiseLowerCommutator_contract, rankTranslation_marked_product]
  rw [← pow_one (Polynomial.X : Polynomial (Level (j + 1))),
    polynomialCoefficientContract_mul_X_pow, polynomialCoefficientContract_mul_C]
  simp only [shiftedExteriorCoeff_difference]
  rw [polynomialCoefficientContract_mul_weight]
  change ((((1 - q) * t) • (MvPolynomial.X 0 : Level (j + 1))) * rankAction j F) *
      (∏ i : Fin j, MvPolynomial.X i.succ) = _
  rw [Fin.prod_univ_succ]
  simp only [Algebra.smul_def]
  ring

end LeanSF.CoefficientField.DyckPolynomial

/-! The actual inverse-Hecke commutator gives both rank identities e16.6. -/


namespace LeanSF.CoefficientField.DyckPolynomial

theorem raiseLowerCommutator_smul (j : ℕ) (c : RationalFunction) (F : Level (j + 1)) :
    raiseLowerCommutator j (c • F) = c • raiseLowerCommutator j F := by
  rw [raiseLowerCommutator_contract, map_smul, map_smul, raiseLowerCommutator_contract]

noncomputable def rankZHat (j : ℕ) (F : Level (j + 1)) : Level (j + 1) :=
  (q ^ j / (t * (1 - q))) • raiseLowerCommutator j (inverseHeckeWord j F)

theorem rankZHat_marked_product (j : ℕ) (F : Level (j + 1))
    (hF : ∀ e : Equiv.Perm (Fin (j + 1)), MvPolynomial.rename e F = F) :
    rankZHat j ((∏ i : Fin (j + 1), MvPolynomial.X i) * F) =
      q ^ j • ((∏ i : Fin (j + 1), MvPolynomial.X i) * rankAction j F) := by
  rw [rankZHat, inverseHeckeWord_symmetric j _ (markedProduct_mul_rename (j + 1) F hF),
    raiseLowerCommutator_marked_product, smul_smul]
  congr 1
  have ht : t ≠ 0 := parameter_ne_zero 1
  have hq : 1 - q ≠ 0 := by
    simpa only [pow_one, q] using one_sub_parameter_pow_ne_zero 0 1 Nat.zero_lt_one
  field_simp

theorem rankZHat_X_zero_marked_product (j : ℕ) (F : Level (j + 1))
    (hF : ∀ e : Equiv.Perm (Fin (j + 1)), MvPolynomial.rename e F = F) :
    rankZHat j (MvPolynomial.X 0 * ((∏ i : Fin (j + 1), MvPolynomial.X i) * F)) =
      (∏ i : Fin (j + 1), MvPolynomial.X i) *
        rankAction j (MvPolynomial.X (Fin.last j) * F) := by
  rw [rankZHat, inverseHeckeWord_X_zero_mul_symmetric j _ (markedProduct_mul_rename (j + 1) F hF),
    raiseLowerCommutator_smul]
  have hm : MvPolynomial.X (Fin.last j) * ((∏ i : Fin (j + 1), MvPolynomial.X i) * F) =
      (∏ i : Fin (j + 1), MvPolynomial.X i) * (MvPolynomial.X (Fin.last j) * F) := by ring
  rw [hm, raiseLowerCommutator_marked_product, smul_smul, smul_smul]
  have ht : t ≠ 0 := parameter_ne_zero 1
  have hq : 1 - q ≠ 0 := by
    simpa only [pow_one, q] using one_sub_parameter_pow_ne_zero 0 1 Nat.zero_lt_one
  have hq0 : q ≠ 0 := parameter_ne_zero 0
  have hc : (q ^ j / (t * (1 - q)) * (q⁻¹) ^ j) * ((1 - q) * t) = 1 := by
    rw [← mul_assoc, div_mul_eq_mul_div, ← mul_pow, mul_inv_cancel₀ hq0, one_pow]
    field_simp
  rw [hc, one_smul]

theorem rankZHat_marked_one (j : ℕ) :
    rankZHat j (∏ i : Fin (j + 1), MvPolynomial.X i) =
      q ^ j • (∏ i : Fin (j + 1), MvPolynomial.X i) := by
  have h := rankZHat_marked_product j (1 : Level (j + 1)) (fun e => map_one _)
  simpa only [mul_one, rankAction_one] using h

noncomputable def rankC (j : ℕ) (F : Level (j + 1)) : Level (j + 1) :=
  MvPolynomial.X 0 * F - rankZHat j (MvPolynomial.X 0 * F)

theorem rankC_marked_product (j : ℕ) (F : Level (j + 1))
    (hF : ∀ e : Equiv.Perm (Fin (j + 1)), MvPolynomial.rename e F = F) :
    rankC j ((∏ i : Fin (j + 1), MvPolynomial.X i) * F) =
      MvPolynomial.X 0 * ((∏ i : Fin (j + 1), MvPolynomial.X i) * F) -
        (∏ i : Fin (j + 1), MvPolynomial.X i) *
          rankAction j (MvPolynomial.X (Fin.last j) * F) := by
  rw [rankC, rankZHat_X_zero_marked_product j F hF]

end LeanSF.CoefficientField.DyckPolynomial
