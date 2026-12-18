module

public import Papers.QtKostka.SquareShape

/-!
# The fillings in the two square examples

We check the reading words and their inverse positions as permutations,
then apply the definitions of cuts and word construction.
-/

@[expose] public section

namespace LeanSF.QtKostka

/-- T = 3124 in the displayed one-based alphabet. -/
def squareT : StandardWord 4 where
  toFun := ![2, 0, 1, 3]
  invFun := ![1, 2, 0, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- T' = 1423 in Example A.11. -/
def squareS : StandardWord 4 where
  toFun := ![0, 3, 1, 2]
  invFun := ![0, 2, 3, 1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The four positions in Example A.8. -/
theorem squareT_positions (a : Fin 4) : squareT.symm a = ![1, 2, 0, 3] a := rfl

/-- The downward edge of the first column is the unique descent. -/
theorem squareT_descents : descents squareShape squareT = {0} := by
  ext i
  simp only [descents, squareShape_domain, Finset.mem_filter, squareShape_lower]
  fin_cases i <;> decide

/-- In T' only the edge in the second column is cut. -/
theorem squareS_descents : descents squareShape squareS = {1} := by
  ext i
  simp only [descents, squareShape_domain, Finset.mem_filter, squareShape_lower]
  fin_cases i <;> decide

/-- The two upper cells are tops regardless of the cuts. -/
theorem square_upper_tops (D : Finset (Fin 4)) :
    segmentTop squareShape D 0 = 0 ∧ segmentTop squareShape D 1 = 1 := by
  have h0 := (uncut_top squareShape D 0).1
  have h1 := (uncut_top squareShape D 1).1
  refine ⟨by omega, ?_⟩
  by_contra h
  have he : segmentTop squareShape D 1 = 0 := by omega
  have hc := (uncut_top squareShape D 1).2.1
  rw [he, (squareShape_cells _).2, (squareShape_cells _).2] at hc
  exact (by decide : ¬ ((![0, 1, 0, 1] : Fin 4 → ℕ) 0 = ![0, 1, 0, 1] 1)) hc

/-- Here p is the third cell, immediately below the first one. -/
theorem square_lower_first : lower squareShape 0 = 2 := squareShape_lower 0

/-- The three segments are the fibers of the top map, namely 1, 24 and 3. -/
theorem squareT_tops : segmentTop squareShape {0} = ![0, 1, 2, 1] := by
  obtain ⟨h0, h1⟩ := square_upper_tops {0}
  have hd0 : (0 : Fin 4) ∈ descentDomain squareShape := by rw [squareShape_domain]; decide
  have hd1 : (1 : Fin 4) ∈ descentDomain squareShape := by rw [squareShape_domain]; decide
  have h2 := top_lower_of_cut (D := {0}) hd0 (by decide)
  have h3 := (top_lower_eq_iff (D := {0}) hd1).mpr (by decide)
  rw [square_lower_first] at h2
  rw [show lower squareShape 1 = 3 from squareShape_lower 1, h1] at h3
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3.symm

/-- The actual segment word is 2312. -/
theorem squareT_word : fillingWord squareShape squareT = ![1, 2, 0, 1] := by
  funext i
  rw [fillingWord, segmentWord, squareT_descents, squareT_tops, squareT_positions]
  fin_cases i <;> rfl

/-- The integer offsets are (1,2,3,8). -/
theorem squareT_offsets : segmentOffsets squareShape {0} = ![1, 2, 3, 8] := by
  funext k
  rw [segmentOffsets, squareT_tops, squareShape_numbers, rectangleSize,
    squareShape_height, squareShape_width]
  fin_cases k <;> decide

/-- The descent order is strict already at the first cell. -/
theorem squareS_earlier :
    descentKey (descents squareShape squareS) < descentKey (descents squareShape squareT) ∧
    fillingKey squareShape squareS < fillingKey squareShape squareT := by
  have h : descentKey (descents squareShape squareS) < descentKey (descents squareShape squareT) := by
    rw [squareS_descents, squareT_descents, descentKey_lt_iff]
    exact ⟨0, fun j hj => (Fin.not_lt_zero j hj).elim, by decide, by decide⟩
  exact ⟨h, (fillingKey_lt_iff _ _ _).mpr (.inl h)⟩

/-- The replacement assigns letters 1214 to the four cells. -/
theorem squareS_letters :
    segmentTop squareShape (replacementCuts {0} 0) = ![0, 1, 0, 3] := by
  have hd : (0 : Fin 4) ∈ descentDomain squareShape := by rw [squareShape_domain]; decide
  funext i
  rw [replacement_letter hd, square_lower_first, squareT_tops]
  fin_cases i <;> decide

/-- Reading by the entries of the second filling gives v' = 1142. -/
theorem squareS_word :
    segmentWord squareShape (replacementCuts {0} 0) squareS = ![0, 0, 3, 1] := by
  funext i
  rw [segmentWord, squareS_letters]
  fin_cases i <;> rfl

end LeanSF.QtKostka
