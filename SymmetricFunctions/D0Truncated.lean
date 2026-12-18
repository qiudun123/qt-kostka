module

public import SymmetricFunctions.MacdonaldPerp

/-! Concrete finite elementary/star-adjoint modes, their stability and self-adjointness. -/

@[expose] public section

namespace LeanSF.CoefficientField

open SymmetricFunction

noncomputable def D0Term (r : ℕ) : Symmetric →ₗ[RationalFunction] Symmetric :=
  (LinearMap.mulLeft RationalFunction (elementary RationalFunction r)).comp
    (starPerp (elementary RationalFunction r))

theorem D0Term_apply (r : ℕ) (f : Symmetric) :
    D0Term r f = elementary RationalFunction r * starPerp (elementary RationalFunction r) f := rfl

theorem D0Term_star_adjoint (r : ℕ) (f g : Symmetric) :
    starForm (D0Term r f) g = starForm f (D0Term r g) := by
  rw [D0Term_apply, D0Term_apply]
  calc
    starForm (elementary RationalFunction r * starPerp (elementary RationalFunction r) f) g =
        starForm (starPerp (elementary RationalFunction r) f)
          (starPerp (elementary RationalFunction r) g) := starPerp_adjoint _ _ _
    _ = starForm (starPerp (elementary RationalFunction r) g)
        (starPerp (elementary RationalFunction r) f) := (starForm_isSymm).eq _ _
    _ = starForm (elementary RationalFunction r * starPerp (elementary RationalFunction r) g) f :=
      (starPerp_adjoint _ _ _).symm
    _ = starForm f (elementary RationalFunction r * starPerp (elementary RationalFunction r) g) :=
      (starForm_isSymm).eq _ _

theorem D0Term_eq_zero_of_degree_lt (r : ℕ) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) (hnr : n < r) : D0Term r f = 0 := by
  rw [D0Term_apply, starPerp_eq_zero_of_degree_lt (elementary_isHomogeneous RationalFunction r) hf hnr,
    mul_zero]

theorem D0Term_isHomogeneous (r : ℕ) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) : IsHomogeneous (D0Term r f) n := by
  by_cases hr : r ≤ n
  · change MvPolynomial.IsWeightedHomogeneous Nat.succ
      (elementary RationalFunction r * starPerp (elementary RationalFunction r) f) n
    have hh := (elementary_isHomogeneous RationalFunction r).mul
      (starPerp_isHomogeneous (elementary_isHomogeneous RationalFunction r) hf)
    simpa only [Nat.add_sub_of_le hr] using hh
  · rw [D0Term_eq_zero_of_degree_lt r hf (by omega)]
    exact MvPolynomial.isWeightedHomogeneous_zero RationalFunction Nat.succ n

theorem D0Term_zero : D0Term 0 = LinearMap.id := by
  apply LinearMap.ext
  intro f
  rw [D0Term_apply, elementary_zero, starPerp_apply, map_one, perp_one, LinearMap.id_apply, one_mul]

noncomputable def D0Truncated (N : ℕ) : Symmetric →ₗ[RationalFunction] Symmetric :=
  ∑ r ∈ Finset.range (N + 1), (-1 : RationalFunction) ^ r • D0Term r

theorem D0Truncated_apply (N : ℕ) (f : Symmetric) :
    D0Truncated N f = ∑ r ∈ Finset.range (N + 1), (-1 : RationalFunction) ^ r • D0Term r f := by
  simp only [D0Truncated, LinearMap.sum_apply, LinearMap.smul_apply]

theorem D0Truncated_star_adjoint (N : ℕ) (f g : Symmetric) :
    starForm (D0Truncated N f) g = starForm f (D0Truncated N g) := by
  simp only [D0Truncated_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [D0Term_star_adjoint]

theorem D0Truncated_isHomogeneous (N : ℕ) {f : Symmetric} {n : ℕ}
    (hf : IsHomogeneous f n) : IsHomogeneous (D0Truncated N f) n := by
  rw [D0Truncated_apply]
  apply (homogeneousSubmodule RationalFunction n).sum_mem
  intro r _
  exact (homogeneousSubmodule RationalFunction n).smul_mem _ (D0Term_isHomogeneous r hf)

theorem D0Truncated_stabilizes {n N K : ℕ} (hnN : n ≤ N) (hNK : N ≤ K)
    {f : Symmetric} (hf : IsHomogeneous f n) : D0Truncated K f = D0Truncated N f := by
  rw [D0Truncated_apply, D0Truncated_apply]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNK))
  intro r _ hr
  have hnr : n < r := by simp only [Finset.mem_range] at hr; omega
  rw [D0Term_eq_zero_of_degree_lt r hf hnr, smul_zero]

theorem D0Truncated_zero : D0Truncated 0 = LinearMap.id := by
  simp only [D0Truncated, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
    one_smul, D0Term_zero]

noncomputable def D0Homogeneous (n : ℕ) :
    homogeneousSubmodule RationalFunction n →ₗ[RationalFunction] homogeneousSubmodule RationalFunction n :=
  ((D0Truncated n).comp (homogeneousSubmodule RationalFunction n).subtype).codRestrict
    (homogeneousSubmodule RationalFunction n) (fun f => D0Truncated_isHomogeneous n f.property)

theorem D0Homogeneous_coe (n : ℕ) (f : homogeneousSubmodule RationalFunction n) :
    (D0Homogeneous n f).val = D0Truncated n f.val := rfl

theorem D0Homogeneous_star_adjoint (n : ℕ) (f g : homogeneousSubmodule RationalFunction n) :
    starPairing n (D0Homogeneous n f) g = starPairing n f (D0Homogeneous n g) := by
  rw [← starForm_homogeneous, ← starForm_homogeneous, D0Homogeneous_coe, D0Homogeneous_coe]
  exact D0Truncated_star_adjoint n f.val g.val

end LeanSF.CoefficientField
