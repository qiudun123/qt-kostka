module

public import Papers.QtKostka.FinalCancellation
public import Papers.QtKostka.TableauFormula

/-!
# The width-two formula of the supplementary Yamanouchi comparison

The two enumerators agree separately at every descent set and
degree. The conclusion about weighted sums uses the actual HHL
identification with the normalized modified Macdonald basis.
-/

@[expose] public section

namespace LeanSF.QtKostka

open SymmetricFunction CoefficientField
open scoped Classical

variable {n : ℕ} {lam : Nat.Partition n} {k : ℕ} {μ : Nat.Partition n} {i : Fin (k-1)} {p : Fin n} {w v : Fin n → Fin k}

/-- The precise subset of the actual content words specified by the suffix condition. -/
noncomputable def suffixWords (lam : Nat.Partition n) : Finset (OutputWord lam) :=
  Finset.univ.filter fun w => Yamanouchi w.val

/-- The refined equality of counts, including empty and out-of-range fibers. -/
theorem narrow_fiber_count (lam : Nat.Partition n) (hm : width μ ≤ 2)
    (D : Finset (Fin n)) (d : ℕ) :
    (exactOdd lam μ d D).card =
      ((suffixWords lam).filter fun w => descents μ w.val = D ∧ fillingDegree μ w.val = d).card := by
  have he := exactOdd_card_signed lam μ D d (partitionLength lam) le_rfl
  rw [staircaseSign_sum hm] at he
  have hh :
      (∑ u ∈ (refinedWords μ D d (partitionLength lam)).filter Yamanouchi,
        staircaseSign (partitionAlternantExponent lam (partitionLength lam)) u) =
        ∑ u ∈ (refinedWords μ D d (partitionLength lam)).filter Yamanouchi,
          if HasContent (partitionRow lam) u then (1 : ℚ) else 0 := by
    exact Finset.sum_congr rfl fun _ hu => staircaseSign_yamanouchi _ (Finset.mem_filter.mp hu).2
  rw [hh,← Finset.sum_filter,Finset.sum_const,nsmul_one] at he
  rw [Nat.cast_injective (R := ℚ) he]
  symm
  apply Finset.card_bij (fun u _ => u.val)
  · intro u hu
    obtain ⟨hy,hd⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_refinedWords.mpr hd,
      (Finset.mem_filter.mp hy).2⟩,u.property⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  · intro u hu
    obtain ⟨hy,hc⟩ := Finset.mem_filter.mp hu
    obtain ⟨hd,hz⟩ := Finset.mem_filter.mp hy
    exact ⟨⟨u,hc⟩,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hz⟩,mem_refinedWords.mp hd⟩,rfl⟩

/-- Schur extraction from the filling sum with completely arbitrary weights q and t. -/
theorem narrow_filling_repr {R : Type*} [CommRing R] (x y : R) (lam : Nat.Partition n)
    (hm : width μ ≤ 2) :
    (schurBasis R n).repr (fillingFunction x y μ) lam =
      ∑ w ∈ suffixWords lam, x ^ inversion μ w.val * y ^ majorIndex μ w.val := by
  have h := sum_fillingWeight x y μ (suffixWords lam) Subtype.val (fun _ => (1 : R))
  simp only [smul_eq_mul,mul_one,Finset.sum_const,nsmul_one] at h
  change _ = ∑ w ∈ suffixWords lam, fillingWeight x y μ w.val
  rw [h,fillingFunction]
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    smul_eq_mul,refinedFunction_repr_odd,narrow_fiber_count lam hm]

/-- The Yamanouchi formula for every partition with at most two columns. -/
theorem narrow_yamanouchi (lam μ : Nat.Partition n) (hm : width μ ≤ 2) :
    modifiedKostka lam μ =
      ∑ w ∈ suffixWords lam, q ^ inversion μ w.val * t ^ majorIndex μ w.val := by
  rw [modifiedKostka,← fillingFunction_eq_basis,narrow_filling_repr q t lam hm]

end LeanSF.QtKostka
