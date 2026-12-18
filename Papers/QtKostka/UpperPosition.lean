module

public import Papers.QtKostka.ExchangeRows
public import Papers.QtKostka.PacketInvariant

/-!
# A sufficient test for oddness from an upper polynomial

An output vector nonzero at a word with no earlier position of
at least its degree has last position there. This follows from the
proved upper bound for the last positions. The original incidence
definition is recovered using the range and normalization theorems.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {μ : Nat.Partition n} {k : ℕ} {α : Fin k → ℕ} {D : Finset (Fin n)} {w : OutputWord lam}

/-- Earlier words on the same descent fiber have lower degree. -/
def EarlierLower (μ : Nat.Partition n) (w : OutputWord lam) : Prop :=
  ∀ u : OutputWord lam, descents μ u.val = descents μ w.val →
    positionKey (standardize u.val) < positionKey (standardize w.val) →
      fillingDegree μ u.val < fillingDegree μ w.val

/-- Extract a last position by minimizing the position key on the nonzero support. -/
theorem odd_of_first_value (u : ContentFiber μ (partitionRow lam) D)
    (hp : EarlierLower μ u.val) {s : ℤ}
    (hs : s = (n.choose 2 : ℤ) - fillingDegree μ u.val.val)
    {f : ContentFiber μ (partitionRow lam) D → ColorField n}
    (hf : f ∈ partitionOutput lam μ D s) (hu : f u ≠ 0) :
    OddFilling (lam := lam) μ u.val := by
  let key (z : ContentFiber μ (partitionRow lam) D) := positionKey (standardize z.val.val)
  let S := Finset.univ.filter fun v => f v ≠ 0
  have he : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image S key ⟨u,he⟩
  have hv' : v ∈ outputLast μ D (partitionRow lam) (partitionRow lam.conjugate) (sortingSteps lam) s := by
    apply mem_outputLast.mpr
    refine ⟨f,hf,(Finset.mem_filter.mp hv).2,?_⟩
    intro z hz
    by_contra hn
    exact hz.not_ge (hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
  have hb := (lastPosition_bounds μ D (partitionRow lam) (partitionRow lam.conjugate)
    (sortingSteps lam) s).2 hv'
  have hd := (mem_lowerLast (rows_total _) v).mp hb
  have hk : key u ≤ key v := by
    by_contra! hl
    have ht := hp v.val (v.property.trans u.property.symm) hl
    omega
  apply oddFilling_of_last u hs
  apply mem_outputLast.mpr
  refine ⟨f,hf,hu,?_⟩
  intro z hz
  by_contra hn
  exact hz.not_ge (hk.trans (hmin z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)))

/-- It suffices to supply a low-degree block invariant vanishing above the descent cutoff. -/
theorem odd_of_upper_value {s : ℕ} (hp : EarlierLower μ w)
    (hs : (s : ℤ) = (n.choose 2 : ℤ) - fillingDegree μ w.val)
    {G : StandardWord n → ColorField n}
    (hG : G ∈ invariantPolynomials μ s (partitionRow lam.conjugate))
    (hz : ∀ T : StandardWord n,
      descentKey (descents μ w.val) < descentKey (descents μ T) → G T = 0)
    (hu : (∑ T ∈ allRefinements w, oppositeProduct (fillingOperator μ true)
      (sortingSteps lam) G T) ≠ 0) : OddFilling μ w := by
  let D := descents μ w.val
  let u : ContentFiber μ (partitionRow lam) D := ⟨w,rfl⟩
  let g (T : DescentFiber μ D) := G T.val
  have hl : FiberLift true G g := ⟨hz,fun _ => rfl⟩
  have hg := hl.invariantLast_of_fixed (rows_total _) hG
  apply odd_of_first_value u hp hs (oppositeSum_mem_output (partitionRow lam) (sortingSteps lam) hg)
  have he := (hl.opposite (sortingSteps lam)).sum_refinements u
  apply ne_of_eq_of_ne he.symm
  exact hu

end LeanSF.QtKostka
