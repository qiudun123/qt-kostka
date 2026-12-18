module

public import Papers.QtKostka.InvariantFunctions

/-!
# Consecutive products used to lift block invariants

For a vector v and an index m we use the r-factor product
T_{m+1-r} ... T_m v. The formulas below are consequences solely of
the defining relations. They work without a basis theorem, any splitting
hypothesis, or division in the coefficient ring.
-/

@[expose] public section

namespace LeanSF.QtKostka

variable {n : ℕ} {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- A natural index for the simple generators. Out-of-range indices give zero. -/
def atGenerator (U : Fin (n - 1) → Module.End K V) (i : ℕ) : Module.End K V :=
  if h : i < n - 1 then U ⟨i, h⟩ else 0

/-- Agreement with the original family for each existing index. -/
theorem atGenerator_val (U : Fin (n - 1) → Module.End K V) (i : Fin (n - 1)) :
    atGenerator U i.val = U i := by
  rw [atGenerator, dite_eq_left i.isLt]

variable {U : Fin (n - 1) → Module.End K V} {t : K} {i j m r : ℕ} {v : V}

/-- Pointwise quadratic identity in natural indices. -/
theorem atGenerator_square (h : TypeAHecke.Relations n t U) (hi : i < n - 1) (v : V) :
    atGenerator U i (atGenerator U i v) =
      (t - 1) • atGenerator U i v + t • v := by
  rw [atGenerator, dite_eq_left hi]
  exact DFunLike.congr_fun (h.1 ⟨i, hi⟩) v

/-- Pointwise braid identity in natural indices. -/
theorem atGenerator_braid (h : TypeAHecke.Relations n t U) (hi : i + 1 < n - 1) (v : V) :
    atGenerator U (i + 1) (atGenerator U i (atGenerator U (i + 1) v)) =
      atGenerator U i (atGenerator U (i + 1) (atGenerator U i v)) := by
  have hi' : i < n - 1 := by omega
  rw [atGenerator, dite_eq_left hi, atGenerator, dite_eq_left hi']
  exact DFunLike.congr_fun (h.2.1 ⟨i, hi'⟩ ⟨i + 1, hi⟩ rfl).symm v

/-- Pointwise distant relation in natural indices. -/
theorem atGenerator_distant (h : TypeAHecke.Relations n t U)
    (hij : i + 1 < j) (hj : j < n - 1) (v : V) :
    atGenerator U i (atGenerator U j v) = atGenerator U j (atGenerator U i v) := by
  have hi : i < n - 1 := by omega
  rw [atGenerator, dite_eq_left hi, atGenerator, dite_eq_left hj]
  exact DFunLike.congr_fun (h.2.2 ⟨i, hi⟩ ⟨j, hj⟩ hij) v

/-- The r-th summand of the elementary parabolic average at the new index m. -/
def parabolicTerm (U : Fin (n - 1) → Module.End K V) (m : ℕ) (v : V) : ℕ → V
  | 0 => v
  | r + 1 => atGenerator U (m - r) (parabolicTerm U m v r)

/-- If the generator lies strictly before all the factors and is distant
from them, it acts on the term as on the initial vector. -/
theorem parabolicTerm_before (h : TypeAHecke.Relations n t U) (hm : m < n - 1)
    (hi : i + r < m) (hv : atGenerator U i v = t • v) :
    atGenerator U i (parabolicTerm U m v r) = t • parabolicTerm U m v r := by
  induction r with
  | zero => exact hv
  | succ r ih =>
    rw [parabolicTerm, atGenerator_distant h (by omega : i + 1 < m - r) (by omega),
      ih (by omega), map_smul]

/-- Past the two neighboring summands a braid moves the generator to
the index immediately to its left. -/
theorem parabolicTerm_after (h : TypeAHecke.Relations n t U) (hm : m < n - 1)
    (hi : i ≤ m) (hr : r ≤ m + 1) (hab : m + 1 < i + r)
    (hv : atGenerator U (i - 1) v = t • v) :
    atGenerator U i (parabolicTerm U m v r) = t • parabolicTerm U m v r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [parabolicTerm]
    by_cases hnear : m - r + 1 = i
    · cases r with
      | zero => omega
      | succ s =>
        have he : m - s = i := by omega
        have hb : m - (s + 1) = i - 1 := by omega
        have hu : i - 1 + 1 = i := by omega
        have ea := atGenerator_braid h (i := i - 1) (by omega)
          (parabolicTerm U m v s)
        rw [hu] at ea
        rw [parabolicTerm, he, hb, ea, parabolicTerm_before h hm (by omega) hv,
          map_smul, map_smul]
    · rw [← atGenerator_distant h (by omega : m - r + 1 < i) (by omega),
        ih (by omega) (by omega), map_smul]

/-- The sum of the two middle terms is fixed with eigenvalue t by the quadratic relation. -/
theorem parabolicTerm_pair (h : TypeAHecke.Relations n t U) (hm : m < n - 1)
    (hi : i + r = m) (v : V) :
    atGenerator U i (parabolicTerm U m v r + parabolicTerm U m v (r + 1)) =
      t • (parabolicTerm U m v r + parabolicTerm U m v (r + 1)) := by
  rw [parabolicTerm, show m - r = i by omega, map_add, atGenerator_square h (by omega),
    sub_smul, one_smul, smul_add]
  abel

end LeanSF.QtKostka
