module

public import Papers.QtKostka.LocalExchange

/-!
# Exchanges on a permutation orbit

The values at the positions are fixed. Switching letters permutes coordinates,
so the three-point identity applies to the six actual neighboring fillings.
The pair may be in either order.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {i j k l : Fin n}

/-- Conjugating an exchange relabels its two letters. -/
theorem switch_conjugate (i j k l : Fin n) (T : StandardWord n) :
    switchLetters i j (switchLetters k l T) =
      switchLetters (Equiv.swap i j k) (Equiv.swap i j l) (switchLetters i j T) := by
  apply Equiv.ext
  intro a
  exact (Equiv.swap i j).injective.map_swap k l (T a)

/-- The two three-step switches have the same endpoint. -/
theorem switch_braid (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (T : StandardWord n) :
    switchLetters i j (switchLetters j k (switchLetters i j T)) =
      switchLetters j k (switchLetters i j (switchLetters j k T)) := by
  rw [switch_conjugate i j, switchLetters_twice, switch_conjugate j k, switchLetters_twice,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_left]

/-- Orbit coordinates are separated whenever the position values are. -/
theorem wordCoordinates_injective {K : Type*} {x : Fin n → K} (hx : Function.Injective x) (T : StandardWord n) :
    Function.Injective (wordCoordinates x T) := hx.comp T.symm.injective

variable {K : Type*} [Field K]

/-- Ordered exchange on functions on a fixed orbit of position values. -/
noncomputable def orbitExchange (t : K) (x : Fin n → K) (i j : Fin n) :
    Module.End K (StandardWord n → K) where
  toFun f T := exchange t (wordCoordinates x T i) (wordCoordinates x T j) (f T)
    (f (switchLetters i j T))
  map_add' f g := by
    funext T
    simp only [Pi.add_apply, exchange]
    ring
  map_smul' a f := by
    funext T
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, exchange]
    ring

/-- Pointwise evaluation of the orbit operator. -/
theorem orbitExchange_apply (t : K) (x : Fin n → K) (i j : Fin n)
    (f : StandardWord n → K) (T : StandardWord n) :
    orbitExchange t x i j f T =
      exchange t (wordCoordinates x T i) (wordCoordinates x T j) (f T)
        (f (switchLetters i j T)) := rfl

variable {x : Fin n → K}

/-- Quadratic equation in the endomorphism algebra. -/
theorem orbitExchange_square (t : K) (hx : Function.Injective x) (hij : i ≠ j) :
    orbitExchange t x i j * orbitExchange t x i j = (t - 1) • orbitExchange t x i j +
      algebraMap K (Module.End K (StandardWord n → K)) t := by
  apply LinearMap.ext
  intro f
  funext T
  change orbitExchange t x i j (orbitExchange t x i j f) T =
    (t - 1) * orbitExchange t x i j f T + t * f T
  simp only [orbitExchange_apply, switchLetters_twice, wordCoordinates_switch,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact exchange_twice t ((wordCoordinates_injective hx T).ne hij) _ _

/-- Adjacent braid, valid for any three distinct letters in the indicated order. -/
theorem orbitExchange_braid (t : K) (hx : Function.Injective x)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    orbitExchange t x i j * orbitExchange t x j k * orbitExchange t x i j =
    orbitExchange t x j k * orbitExchange t x i j * orbitExchange t x j k := by
  apply LinearMap.ext
  intro f
  funext T
  simp only [Module.End.mul_apply, orbitExchange_apply, switchLetters_twice,
    wordCoordinates_switch, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hij hik, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    switch_braid hij hjk hik]
  have ho := wordCoordinates_injective hx T
  exact exchange_three t (ho.ne hij) (ho.ne hjk) (ho.ne hik) _ _ _ _ _ _

/-- Disjoint exchanges commute. -/
theorem orbitExchange_distant (t : K) (x : Fin n → K)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    orbitExchange t x i j * orbitExchange t x k l =
    orbitExchange t x k l * orbitExchange t x i j := by
  apply LinearMap.ext
  intro f
  funext T
  simp only [Module.End.mul_apply, orbitExchange_apply, wordCoordinates_switch,
    switch_conjugate i j k l, Equiv.swap_apply_of_ne_of_ne hik hil,
    Equiv.swap_apply_of_ne_of_ne hjk hjl, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
    Equiv.swap_apply_of_ne_of_ne hil.symm hjl.symm]
  exact exchange_four _ _ _ _ _ _ _ _ _

end LeanSF.QtKostka
