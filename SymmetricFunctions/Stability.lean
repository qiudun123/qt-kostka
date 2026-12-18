module

public import SymmetricFunctions.Stable

/-! Setting the first actual alphabet variable to zero is compatible with specialization. -/

@[expose] public section

namespace LeanSF

namespace FiniteSymmetricPolynomial

theorem esymm_zero_cons {R : Type*} [CommSemiring R] (s : Multiset R) (k : ℕ) :
    (0 ::ₘ s).esymm k = s.esymm k := by
  cases k <;> simp [Multiset.esymm, Multiset.map_map]

/-- On actual alphabet variables: set `x_0=0` and send `x_(i+1)` to `x_i`. -/
noncomputable def zeroFirst (R : Type*) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval (Fin.cases 0 MvPolynomial.X)

theorem zeroFirst_esymm (R : Type*) [CommSemiring R] (n k : ℕ) :
    zeroFirst R n (MvPolynomial.esymm (Fin (n + 1)) R k) =
      MvPolynomial.esymm (Fin n) R k := by
  rw [zeroFirst, MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have h : Finset.univ.val.map (Fin.cases 0 MvPolynomial.X :
      Fin (n + 1) → MvPolynomial (Fin n) R) =
      0 ::ₘ Finset.univ.val.map MvPolynomial.X := by
    simp [Fin.univ_succ, Function.comp_def]
  rw [h, esymm_zero_cons, ← MvPolynomial.esymm_eq_multiset_esymm]

theorem zeroFirst_esymmAlgHom (R : Type*) [CommSemiring R] (n m : ℕ)
    (p : MvPolynomial (Fin m) R) :
    zeroFirst R n (MvPolynomial.esymmAlgHom (Fin (n + 1)) R m p).val =
      (MvPolynomial.esymmAlgHom (Fin n) R m p).val := by
  have h : (zeroFirst R n).comp
      ((MvPolynomial.symmetricSubalgebra (Fin (n + 1)) R).val.comp
        (MvPolynomial.esymmAlgHom (Fin (n + 1)) R m)) =
      (MvPolynomial.symmetricSubalgebra (Fin n) R).val.comp
        (MvPolynomial.esymmAlgHom (Fin n) R m) := by
    ext i : 1
    simp only [AlgHom.comp_apply, MvPolynomial.esymmAlgHom, MvPolynomial.aeval_X]
    exact zeroFirst_esymm R n _
  exact DFunLike.congr_fun h p

theorem zeroFirst_isSymmetric (R : Type*) [CommRing R] (n : ℕ)
    (f : FiniteSymmetricPolynomial R (n + 1)) :
    (zeroFirst R n f.val).IsSymmetric := by
  obtain ⟨p, hp⟩ := MvPolynomial.esymmAlgHom_fin_surjective R
    (n := n + 1) (m := n + 1) le_rfl f
  rw [← hp, zeroFirst_esymmAlgHom]
  exact (MvPolynomial.esymmAlgHom (Fin n) R (n + 1) p).property

/-- The actual zero-variable restriction, with symmetry proved rather than assumed. -/
noncomputable def restrict (R : Type*) [CommRing R] (n : ℕ) :
    FiniteSymmetricPolynomial R (n + 1) →ₐ[R] FiniteSymmetricPolynomial R n :=
  ((zeroFirst R n).comp (MvPolynomial.symmetricSubalgebra (Fin (n + 1)) R).val).codRestrict _
    (fun f => zeroFirst_isSymmetric R n f)

@[simp] theorem coe_restrict (R : Type*) [CommRing R] (n : ℕ)
    (f : FiniteSymmetricPolynomial R (n + 1)) :
    (restrict R n f : MvPolynomial (Fin n) R) = zeroFirst R n f.val := rfl

end FiniteSymmetricPolynomial

namespace SymmetricFunction

theorem restrict_specialize (R : Type*) [CommRing R] (n : ℕ) (f : SymmetricFunction R) :
    FiniteSymmetricPolynomial.restrict R n (specialize R (n + 1) f) = specialize R n f := by
  have h : (FiniteSymmetricPolynomial.restrict R n).comp (specialize R (n + 1)) =
      specialize R n := by
    ext i : 1
    simp only [AlgHom.comp_apply, specialize, MvPolynomial.aeval_X]
    apply Subtype.ext
    change FiniteSymmetricPolynomial.zeroFirst R n
      (MvPolynomial.esymm (Fin (n + 1)) R (i + 1)) = MvPolynomial.esymm (Fin n) R (i + 1)
    exact FiniteSymmetricPolynomial.zeroFirst_esymm R n _
  exact DFunLike.congr_fun h f

end SymmetricFunction
end LeanSF
