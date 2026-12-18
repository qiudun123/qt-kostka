module

public import Papers.QtKostka.ColorReduction

/-!
# Polynomial certificates on the actual orbit

Store each exponent vector with a binary polynomial in the color
generator. The degree bound is taken only in the orbit coordinates.
-/

@[expose] public section

namespace LeanSF.QtKostka

open MvPolynomial
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ}

/-- One exponent vector with its field coefficient encoded in binary. -/
abbrev OrbitTerm (n : ℕ) := (Fin n → ℕ) × ℕ

/-- The function represented by a single term. -/
noncomputable def orbitTerm (μ : Nat.Partition n) (p : OrbitTerm n) :
    StandardWord n → ColorField n :=
  bitValue n p.2 • coloredMonomial μ p.1 (zeroColor n)

/-- A finite polynomial evaluated on actual standard fillings. -/
noncomputable def orbitList (μ : Nat.Partition n) (L : List (OrbitTerm n)) :
    StandardWord n → ColorField n := (L.map (orbitTerm μ)).sum

/-- A single term with admissible total degree is in the filtered orbit space. -/
theorem orbitTerm_mem (μ : Nat.Partition n) (p : OrbitTerm n) {s : ℕ}
    (hp : exponentSum p.1 ≤ s) : orbitTerm μ p ∈ fillingSpace μ s := by
  let _ : Fact (Irreducible (colorPolynomial n)) := ⟨colorPolynomial_irreducible n⟩
  apply Submodule.smul_mem
  apply (mem_fillingSpace μ (Int.natCast_nonneg s) _).mpr
  refine ⟨∏ i, X i ^ p.1 i,?_,?_⟩
  · apply Int.ofNat_le.mpr
    apply (totalDegree_finsetProd _ _).trans
    simpa only [totalDegree_X_pow,exponentSum] using hp
  · intro T
    simp [coloredMonomial,colorPower,zeroColor]

/-- The full polynomial is in the same filtered space. -/
theorem orbitList_mem (μ : Nat.Partition n) (L : List (OrbitTerm n)) {s : ℕ}
    (h : ∀ p ∈ L, exponentSum p.1 ≤ s) : orbitList μ L ∈ fillingSpace μ s := by
  induction L with
  | nil => simp [orbitList]
  | cons p L ih =>
    rw [orbitList,List.map_cons,List.sum_cons]
    exact Submodule.add_mem _ (orbitTerm_mem _ _ (h p List.mem_cons_self))
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- Addition of an ordered list of masks. -/
def xorList (L : List ℕ) : ℕ := L.foldr (· ^^^ ·) 0

/-- Addition is computed before any reduction by the field relation. -/
theorem bitValue_xorList (n : ℕ) (L : List ℕ) :
    bitValue n (xorList L) = (L.map (bitValue n)).sum := by
  induction L with
  | nil => exact bitValue_zero n
  | cons a l ih =>
    change bitValue n (a ^^^ xorList l) = _
    rw [bitValue_xor,ih,List.map_cons,List.sum_cons]

/-- Reading a monomial exponent on a given word. -/
def orbitMask (B : Fin n → ℕ) (g : Fin n → Fin n) (p : OrbitTerm n) : ℕ :=
  p.2 <<< (∑ j, B j * p.1 (g j))

/-- Read a whole polynomial from the list of terms. -/
def orbitMasks (B : Fin n → ℕ) (g : Fin n → Fin n) (L : List (OrbitTerm n)) : ℕ :=
  xorList (L.map (orbitMask B g))

/-- Equality with the original coordinates, including the label of every box. -/
theorem orbitMask_value (B : Fin n → ℕ) (hB : ∀ j, boxLabel (reading μ j) = B j)
    (T : StandardWord n) (p : OrbitTerm n) :
    bitValue n (orbitMask B T p) = orbitTerm μ p T := by
  rw [orbitMask,bitValue_shift,orbitTerm,Pi.smul_apply,smul_eq_mul,
    ← placementColor_power,placementColor]
  simp only [hB,zeroColor,zero_add,colorPower_colorOf,Function.comp_apply]

/-- Exact evaluation of a polynomial by masks. -/
theorem orbitMasks_value (B : Fin n → ℕ) (hB : ∀ j, boxLabel (reading μ j) = B j)
    (T : StandardWord n) (L : List (OrbitTerm n)) :
    bitValue n (orbitMasks B T L) = orbitList μ L T := by
  induction L with
  | nil => exact bitValue_zero n
  | cons p L ih =>
    change bitValue n (orbitMask B T p ^^^ orbitMasks B T L) = _
    rw [bitValue_xor,orbitMask_value B hB,ih]
    simp only [orbitList,List.map_cons,List.sum_cons,Pi.add_apply]

end LeanSF.QtKostka
