module

public import Papers.QtKostka.TableauLift

/-!
# Local Hecke identities at a standard tableau

Global injectivity of contents fails as soon as a diagram contains a
square. We only apply the scalar identities at labels in one interval
of two or three consecutive labels, where separation has been proved.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n}

/-- The quadratic relation for ambient exchanges evaluated at a standard tableau. -/
theorem contentExchange_square (i : Fin (n-1)) (F : StandardWord n → ColorField n)
    (x : SYT lam) :
    contentExchange lam i (contentExchange lam i F) x.val =
      (tau n - 1) * contentExchange lam i F x.val + tau n * F x.val := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  simp only [contentExchange_apply, tableauValue_adjacent, positionSwap, Equiv.swap_apply_left,
    Equiv.swap_apply_right, show adjacentWord i (adjacentWord i x.val) = x.val from
      switchLetters_twice _ _ _]
  exact exchange_twice (tau n) (x.property.adjacent_ne i) _ _

/-- The braid identity only needs distinct coordinates on three consecutive labels. -/
theorem contentExchange_braid {i j : Fin (n-1)} (hij : i.val + 1 = j.val)
    (F : StandardWord n → ColorField n) (x : SYT lam) :
    contentExchange lam i (contentExchange lam j (contentExchange lam i F)) x.val =
      contentExchange lam j (contentExchange lam i (contentExchange lam j F)) x.val := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have he : largeLetter i = smallLetter j := Fin.ext hij
  have hl := smallLetter_lt i
  have hd := x.property.adjacent_ne i
  rw [he] at hl hd
  have hr := smallLetter_lt j
  have ha := hl.trans hr
  have hu := x.property.value_ne ha (by
    change j.val + 1 ≤ i.val + 2
    omega)
  simp only [contentExchange_apply, tableauValue, adjacentWord, he, switchLetters_twice,
    wordCoordinates_switch, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hl.ne ha.ne, Equiv.swap_apply_of_ne_of_ne ha.ne' hr.ne',
    switch_braid hl.ne hr.ne ha.ne]
  exact exchange_three (tau n) hd (x.property.adjacent_ne j) hu _ _ _ _ _ _

/-- Disjoint exchanges require no coordinate separation even off the standard tableaux. -/
theorem contentExchange_distant (lam : Nat.Partition n) {i j : Fin (n-1)}
    (hij : i.val + 1 < j.val) : contentExchange lam i * contentExchange lam j =
      contentExchange lam j * contentExchange lam i := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  have hl := smallLetter_lt i
  have hm : largeLetter i < smallLetter j := hij
  have hr := smallLetter_lt j
  exact orbitExchange_distant (tau n) (contentPower lam)
    (hl.trans hm).ne ((hl.trans hm).trans hr).ne hm.ne (hm.trans hr).ne

end LeanSF.QtKostka
