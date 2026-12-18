module

public import Papers.QtKostka.WordMoments

/-!
# Evaluation of the common first moment

Counting directed pairs of differently labeled positions gives the
same answer as counting unordered pairs with a strict order of the two
labels. The calculation applies separately to each pair of letters.
-/

@[expose] public section

namespace LeanSF.QtKostka

open scoped Classical

variable {n k : ℕ} {α : Fin k → ℕ} {w : Fin n → Fin k}

/-- Number of pairs of labels in different blocks. -/
def mixedPairs (α : Fin k → ℕ) : ℕ := ∑ a, α a * ∑ b ∈ Finset.Ioi a, α b

/-- The sum of all blocks strictly following a. -/
theorem tail_blocks (hα : IsWeakComposition n α) (a : Fin k) :
    (∑ b ∈ Finset.Ioi a, α b) = n - blockEnd α a := by
  have hd : Disjoint (Finset.Iic a) (Finset.Ioi a) :=
    Finset.disjoint_left.mpr fun _ hl hr => (Finset.mem_Ioi.mp hr).not_ge (Finset.mem_Iic.mp hl)
  have hu : Finset.Iic a ∪ Finset.Ioi a = Finset.univ := by
    ext b
    simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi, Finset.mem_univ, iff_true]
    exact le_or_gt b a
  have he := Finset.sum_union hd (f := α)
  rw [hu, show ∑ b, α b = n from hα] at he
  unfold blockEnd
  omega

/-- The maximum sum of the individual block bounds equals the mixed pair count. -/
theorem mixedPairs_eq (hα : IsWeakComposition n α) :
    mixedPairs α = ∑ a, α a * (n - blockEnd α a) := by
  simp only [mixedPairs, tail_blocks hα]

/-- A sum over positions of a function of the letter can be grouped by the fixed content. -/
theorem sum_by_letter (hw : HasContent α w) (f : Fin k → ℕ) :
    (∑ i, f (w i)) = ∑ a, α a * f a := by
  rw [← Finset.sum_fiberwise' Finset.univ w f]
  unfold HasContent at hw
  simp only [Finset.sum_const, hw, smul_eq_mul]

/-- Count a pair with a specified smaller letter and larger letter in either order. -/
theorem count_two_letters (hw : HasContent α w) {a b : Fin k} (hab : a < b) :
    ((positionPairs n).filter fun p =>
      (w p.1 = a ∧ w p.2 = b) ∨ (w p.1 = b ∧ w p.2 = a)).card = α a * α b := by
  let s := Finset.univ.filter fun i => w i = a
  let u := Finset.univ.filter fun j => w j = b
  have he : (s ×ˢ u).card = α a * α b := by rw [Finset.card_product, hw a, hw b]
  rw [← he]
  symm
  apply Finset.card_bij (fun p _ => if p.1 < p.2 then p else (p.2, p.1))
  · rintro ⟨i, j⟩ hp
    have h := Finset.mem_product.mp hp
    have hi := (Finset.mem_filter.mp h.1).2
    have hj := (Finset.mem_filter.mp h.2).2
    change w i = a at hi
    change w j = b at hj
    have hn : i ≠ j := fun e => hab.ne (hi.symm.trans ((congrArg w e).trans hj))
    rcases lt_or_gt_of_ne hn with hl | hl
    · simp [positionPairs, hl, hi, hj]
    · simp [positionPairs, hl, hl.not_gt, hi, hj]
  · rintro ⟨i, j⟩ hp ⟨l, m⟩ hq
    simp only [s, u, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    change (if i < j then (i, j) else (j, i)) =
      (if l < m then (l, m) else (m, l)) → (i, j) = (l, m)
    split_ifs <;> simp only [Prod.mk.injEq] <;> grind
  · rintro ⟨i, j⟩ hp
    simp only [positionPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at hp
    rcases hp with ⟨h, ⟨hi, hj⟩ | ⟨hi, hj⟩⟩
    · exact ⟨(i, j), by simp [s, u, hi, hj], ite_eq_left h⟩
    · exact ⟨(j, i), by simp [s, u, hi, hj], ite_eq_right h.not_gt⟩

/-- All distinct letter pairs in a word, reordered by increasing letter. -/
theorem count_unequal (hw : HasContent α w) :
    (∑ p ∈ positionPairs n, if w p.1 ≠ w p.2 then 1 else 0) = mixedPairs α := by
  have hd : (∑ i, ∑ j, if w i < w j then 1 else 0) = mixedPairs α := by
    calc
      _ = ∑ i, ∑ b ∈ Finset.Ioi (w i), α b := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← count_letters hw, Finset.card_filter]
        simp only [Finset.mem_Ioi]
      _ = _ := sum_by_letter hw (fun a => ∑ b ∈ Finset.Ioi a, α b)
  rw [← hd, positionPairs, Finset.sum_filter, Finset.sum_product]
  have e : (∑ i, ∑ j, if i < j then if w i ≠ w j then 1 else 0 else 0) =
      (∑ i, ∑ j, if i < j ∧ w i < w j then 1 else 0) +
      ∑ i, ∑ j, if i < j ∧ w j < w i then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> omega
  rw [e, Finset.sum_comm (f := fun i j => if i < j ∧ w j < w i then 1 else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp
  · split_ifs <;> omega

/-- Uniformity of the first moment over all diagrams of the given size. -/
theorem twice_sum_degrees (μ : Nat.Partition n) (α : Fin k → ℕ) :
    2 * (∑ v : ContentWords n α, fillingDegree μ v.val) =
      Fintype.card (ContentWords n α) * mixedPairs α := by
  rw [sum_degree_eq_ordinary]
  simp only [ordinaryInversions, Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ = ∑ p ∈ positionPairs n, ∑ v : ContentWords n α, if v.val p.1 ≠ v.val p.2 then 1 else 0 :=
      Finset.sum_congr rfl fun p _ => twice_wins α p.1 p.2
    _ = _ := by
      rw [Finset.sum_comm]
      calc
        _ = ∑ _v : ContentWords n α, mixedPairs α :=
          Finset.sum_congr rfl fun v _ => count_unequal v.property
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end LeanSF.QtKostka
