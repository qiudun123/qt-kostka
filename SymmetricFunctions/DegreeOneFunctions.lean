module

public import SymmetricFunctions.CompleteSpecialization
public import SymmetricFunctions.PowerSum

/-! The degree-one complete function agrees with the actual elementary generator over every commutative ring. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

theorem complete_one (R : Type*) [CommRing R] : complete R 1 = elementary R 1 := by
  apply (eq_iff_specialize R _ _).mpr
  intro N
  apply Subtype.ext
  simp only [specialize_complete, specialize_elementary, FiniteSymmetricPolynomial.coe_elementary,
    MvPolynomial.hsymm_one, MvPolynomial.esymm_one]

end LeanSF.SymmetricFunction
