module

public import SymmetricFunctions.PartitionProducts
public import SymmetricFunctions.MonomialCoefficients

/-! The actual partition shape of a finite alphabet exponent has exactly its elementary product. -/

@[expose] public section

namespace LeanSF

noncomputable def exponentSym {ι : Type*} {n : ℕ} (d : ι →₀ ℕ) (hd : d.degree = n) : Sym ι n :=
  ⟨d.toMultiset, (Finsupp.card_toMultiset d).trans hd⟩

@[simp] theorem exponentSym_exponent {ι : Type*} [DecidableEq ι] {n : ℕ}
    (d : ι →₀ ℕ) (hd : d.degree = n) : (exponentSym d hd).val.toFinsupp = d :=
  Multiset.toFinsupp.apply_symm_apply d

namespace SymmetricFunction

theorem elementaryProduct_ofSym (R : Type*) [CommSemiring R] {ι : Type*} [DecidableEq ι]
    {n : ℕ} (a : Sym ι n) :
    elementaryProduct R (Nat.Partition.ofSym a) = ∏ j ∈ a.val.toFinset, elementary R (a.val.count j) := by
  simp only [elementaryProduct, Nat.Partition.ofSym, Multiset.map_map, Finset.prod_eq_multiset_prod,
    Multiset.toFinset_val, Function.comp_def]

theorem elementaryProduct_exponentSym (R : Type*) [CommSemiring R] {ι : Type*} [DecidableEq ι]
    {n : ℕ} (d : ι →₀ ℕ) (hd : d.degree = n) :
    elementaryProduct R (Nat.Partition.ofSym (exponentSym d hd)) =
      ∏ j ∈ d.support, elementary R (d j) := by
  rw [elementaryProduct_ofSym]
  simp only [exponentSym, Finsupp.toFinset_toMultiset, Finsupp.count_toMultiset]

theorem prod_elementary_eq_exponentShape (R : Type*) [CommSemiring R] {ι : Type*} [DecidableEq ι]
    {n : ℕ} (d : ι →₀ ℕ) (hd : d.degree = n) (s : Finset ι) (hs : d.support ⊆ s) :
    (∏ j ∈ s, elementary R (d j)) = elementaryProduct R (Nat.Partition.ofSym (exponentSym d hd)) := by
  rw [elementaryProduct_exponentSym]
  symm
  apply Finset.prod_subset hs
  intro j _ hj
  have hz : d j = 0 := by simpa using hj
  rw [hz, elementary_zero]

end SymmetricFunction

end LeanSF
