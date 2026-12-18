module

public import SymmetricFunctions.Stable

/-! Coefficient changes commute with finite alphabet specialization. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

noncomputable def mapCoefficients {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) : SymmetricFunction R →+* SymmetricFunction S :=
  MvPolynomial.map φ

@[simp] theorem mapCoefficients_elementary {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (k : ℕ) : mapCoefficients φ (elementary R k) = elementary S k := by
  cases k <;> simp [mapCoefficients, elementary]

@[simp] theorem mapCoefficients_id (R : Type*) [CommSemiring R] (f : SymmetricFunction R) :
    mapCoefficients (RingHom.id R) f = f := MvPolynomial.map_id f

theorem mapCoefficients_comp {R S T : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring T]
    (φ : R →+* S) (ψ : S →+* T) (f : SymmetricFunction R) :
    mapCoefficients ψ (mapCoefficients φ f) = mapCoefficients (ψ.comp φ) f :=
  MvPolynomial.map_map _ _ _

theorem specialize_mapCoefficients {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (n : ℕ) (f : SymmetricFunction R) :
    (specialize S n (mapCoefficients φ f)).val = MvPolynomial.map φ (specialize R n f).val := by
  rw [specialize_coe, specialize_coe]
  change MvPolynomial.eval₂ MvPolynomial.C (fun i => MvPolynomial.esymm (Fin n) S (i + 1))
      (MvPolynomial.map φ f) =
    MvPolynomial.map φ (MvPolynomial.eval₂ MvPolynomial.C
      (fun i => MvPolynomial.esymm (Fin n) R (i + 1)) f)
  symm
  simpa only [Function.comp_def, MvPolynomial.map_esymm] using
    (MvPolynomial.map_eval₂ φ (fun i => MvPolynomial.esymm (Fin n) R (i + 1)) f)

end LeanSF.SymmetricFunction
