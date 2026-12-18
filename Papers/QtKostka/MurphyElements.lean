module

public import Papers.QtKostka.MurphyExchange

/-!
# Murphy elements of the presented algebra

The initial scalar t^n compensates for the uniform shift of diagonal
contents. The recursion uses natural numbers with the generator bound
checked explicitly at each step.
-/

@[expose] public section

namespace LeanSF.QtKostka

open TypeAHecke

variable {n : ℕ} {lam : Nat.Partition n} {K : Type*} [Field K]

/-- The shifted multiplicative Jucys-Murphy elements, with zero outside the recursion range. -/
noncomputable def murphyElement (n : ℕ) (t : K) : ℕ → Hecke n t
  | 0 => algebraMap K _ (t^n)
  | j+1 => if h : j < n-1 then
      t⁻¹ • (generator n t ⟨j,h⟩ * murphyElement n t j * generator n t ⟨j,h⟩)
    else 0

/-- The initial element is scalar. -/
theorem murphyElement_zero (n : ℕ) (t : K) :
    murphyElement n t 0 = algebraMap K _ (t^n) := by rw [murphyElement]

/-- Recursion at every existing neighbor, with no out-of-range term. -/
theorem murphyElement_step (t : K) (i : Fin (n-1)) :
    murphyElement n t (largeLetter i).val = t⁻¹ •
      (generator n t i * murphyElement n t (smallLetter i).val * generator n t i) := by
  change murphyElement n t (i.val+1) = _
  rw [murphyElement, dite_eq_left i.isLt]
  rfl

/-- The element in the original algebra indexed by a label that occurs. -/
noncomputable def contentElement (n : ℕ) (a : Fin n) : Hecke n (tau n) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact murphyElement n (tau n) a.val

/-- Recursion with the actual primitive root of the manuscript. -/
theorem contentElement_step (i : Fin (n-1)) :
    let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
    contentElement n (largeLetter i) = (tau n)⁻¹ •
      (generator n (tau n) i * contentElement n (smallLetter i) * generator n (tau n) i) := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  exact murphyElement_step (tau n) i

end LeanSF.QtKostka
