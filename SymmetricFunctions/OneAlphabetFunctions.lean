module

public import SymmetricFunctions.OneAlphabet
public import SymmetricFunctions.CompleteSpecialization

/-! Elementary and complete functions on the actual one-letter alphabet {1}. -/

@[expose] public section

namespace LeanSF.SymmetricFunction

@[simp] theorem oneAlphabet_complete (R : Type*) [CommRing R] (n : ℕ) :
    oneAlphabet R (complete R n) = 1 := by
  classical
  change MvPolynomial.aeval (fun _ : Fin 1 => (1 : R)) (specialize R 1 (complete R n)).val = 1
  rw [specialize_complete]
  simp [MvPolynomial.hsymm, map_multiset_prod, Multiset.map_map]

@[simp] theorem oneAlphabet_elementary_one (R : Type*) [CommRing R] :
    oneAlphabet R (elementary R 1) = 1 := by
  change MvPolynomial.aeval (fun _ : Fin 1 => (1 : R)) (specialize R 1 (elementary R 1)).val = 1
  rw [specialize_elementary]
  change MvPolynomial.aeval (fun _ : Fin 1 => (1 : R)) (MvPolynomial.esymm (Fin 1) R 1) = 1
  simp

theorem oneAlphabet_elementary_eq_zero (R : Type*) [CommRing R] (n : ℕ) (hn : 1 < n) :
    oneAlphabet R (elementary R n) = 0 := by
  change MvPolynomial.aeval (fun _ : Fin 1 => (1 : R)) (specialize R 1 (elementary R n)).val = 0
  rw [specialize_elementary]
  change MvPolynomial.aeval (fun _ : Fin 1 => (1 : R)) (MvPolynomial.esymm (Fin 1) R n) = 0
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  apply Multiset.esymm_of_card_lt
  simpa using hn

end LeanSF.SymmetricFunction
