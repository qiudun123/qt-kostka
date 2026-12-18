module

public import QtKostka.ChallengeDefs
public import Papers.QtKostka.Main

public section

/-! Identification of the independent finite-alphabet specification with the normalized basis. -/

namespace QtKostka.Bridge

open Challenge LeanSF LeanSF.SymmetricFunction LeanSF.CoefficientField
open scoped Classical
variable {n : ℕ}

/-- Ordinary letters in the specification agree with the elementary-coordinate map. -/
theorem letters_eq (m : ℕ) (F : Sym) :
    letters m F = (specialize K m F).val :=
  (specialize_coe K m F).symm

/-- The finite tests characterize the stable power sum. -/
theorem power_iff (r : ℕ+) (P : Sym) :
    IsPower r P ↔ P = powerSum K r := by
  constructor
  · rintro ⟨hp, h⟩
    apply eq_of_specialize_of_degree_le K (le_refl (r : ℕ))
      (degree_le_of_isHomogeneous hp) (degree_le_of_isHomogeneous (powerSum_isHomogeneous K r))
    exact Subtype.ext ((letters_eq _ P).symm.trans ((h r).trans (specialize_powerSum K r r).symm))
  · rintro rfl
    exact ⟨powerSum_isHomogeneous K r,
      fun m => (letters_eq _ _).trans (specialize_powerSum K m r)⟩

/-- In particular the plethystic condition forces the given algebra map on the whole algebra. -/
theorem scales_iff (i : Fin 2) (A : Sym →ₐ[K] Sym) :
    Scales (parameter i) A ↔ A = (oneMinusParameter i).toAlgHom := by
  constructor
  · intro h
    apply power_algHom_ext
    intro r
    exact (h r _ ((power_iff r _).mpr rfl)).trans (oneMinusParameter_powerSum i r).symm
  · rintro rfl r P h
    rw [(power_iff r P).mp h]
    exact oneMinusParameter_powerSum i r

/-- Testing in n letters is sufficient for uniqueness. The converse includes every smaller
alphabet, where individual terms can vanish. -/
theorem expands_iff (F : homogeneousSubmodule K n) (c : Nat.Partition n → K) :
    Expands F.val c ↔ ⇑((schurBasis K n).repr F) = c := by
  constructor
  · intro h
    have e : F = ∑ lam, c lam • schurBasis K n lam := by
      apply homogeneousPolynomialSpecialize_injective K (le_refl n)
      rw [map_sum]
      simp only [map_smul, homogeneousPolynomialSpecialize_schurBasis]
      rw [homogeneousPolynomialSpecialize_apply, ← letters_eq]
      exact h n
    rw [e]
    exact (schurBasis K n).repr_sum_self c
  · rintro rfl m
    rw [letters_eq]
    change homogeneousPolynomialSpecialize K m n F =
      ∑ lam, (schurBasis K n).repr F lam • finiteSchur K m lam
    have e := congrArg (homogeneousPolynomialSpecialize K m n) ((schurBasis K n).sum_repr F)
    simp only [map_sum, map_smul, homogeneousPolynomialSpecialize_schurBasis] at e
    exact e.symm

/-- A flag is exactly the corresponding scaled Schur support condition. -/
theorem flag_iff (i : Fin 2) (μ : Nat.Partition n) (F : homogeneousSubmodule K n) :
    Flag μ (parameter i) F.val ↔
      ∀ ν, (schurBasis K n).repr
        (homogeneousPowerScaleEquiv K (oneMinusParameterUnit i) n F) ν ≠ 0 →
        partitionDominanceLE μ ν := by
  let G := homogeneousPowerScaleEquiv K (oneMinusParameterUnit i) n F
  constructor
  · rintro ⟨A,c,hA,he,hc⟩
    rw [(scales_iff i A).mp hA] at he
    have e := (expands_iff G c).mp he
    subst c
    exact hc
  · intro h
    exact ⟨_,_,(scales_iff i _).mpr rfl,(expands_iff G _).mpr rfl,h⟩

/-- The two flags have different parameters and the second uses the conjugate partition. -/
theorem conditions_iff (μ : Nat.Partition n) (F : homogeneousSubmodule K n) :
    IsModified μ F.val ↔ modifiedMacdonaldConditions n μ F := by
  have h : MvPolynomial.aeval (fun _ : Fin 1 => (1 : K)) (letters 1 F.val) =
      macdonaldNormalization n F := by rw [letters_eq]; rfl
  constructor
  · rintro ⟨_,ha,hb,hc⟩
    exact ⟨⟨(flag_iff 0 μ F).mp ha,(flag_iff 1 μ.conjugate F).mp hb⟩,h.symm.trans hc⟩
  · rintro ⟨⟨ha,hb⟩,hc⟩
    exact ⟨F.property,(flag_iff 0 μ F).mpr ha,(flag_iff 1 μ.conjugate F).mpr hb,h.trans hc⟩

/-- Both directions, including the existence direction. -/
theorem modified_iff (μ : Nat.Partition n) (F : Sym) :
    IsModified μ F ↔ F = modifiedMacdonald μ := by
  constructor
  · intro h
    let f : homogeneousSubmodule K n := ⟨F,h.1⟩
    exact modifiedMacdonald_unique n μ f ((conditions_iff μ f).mp h)
  · rintro rfl
    exact (conditions_iff μ _).mpr (modifiedMacdonaldBasis_conditions n μ)

/-- The candidate column is precisely the Schur coordinate vector. -/
theorem column_iff (μ : Nat.Partition n) (c : Nat.Partition n → K) :
    IsColumn μ c ↔ c = fun lam => modifiedKostka lam μ := by
  constructor
  · rintro ⟨F,h,e⟩
    rw [(modified_iff μ F).mp h] at e
    exact ((expands_iff (modifiedMacdonaldBasis n μ) c).mp e).symm
  · rintro rfl
    exact ⟨_,(modified_iff μ _).mpr rfl,(expands_iff (modifiedMacdonaldBasis n μ) _).mpr rfl⟩

end QtKostka.Bridge
