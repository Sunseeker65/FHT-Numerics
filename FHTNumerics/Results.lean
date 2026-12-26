import FHTNumerics.Fifth
import FHTNumerics.LastEight
import FHTNumerics.Signs
import FHTNumerics.Values

/-!
# Results: the twenty numbers r are not zero

p = 5 are the sixth powers of the masses, p = 7 the eighth powers, n = 1/3, 1/2, 2/3 are the ratios
An = 432α, 180α, 67.5α. n = 1/5, …, 4/5 follow from the signs
of u₅, n = 1/7, …, 6/7 from those of u₇.
-/

namespace FHTNum
set_option linter.unusedVariables false

/-- The one inequality that n = 2/3 needs. -/
theorem gamma_gap : Kg (2 / 3) * Gi 4 (2 / 3) < 6 / 5 * Gi 4 (7 / 3) := by
  have a := value_two_twothirds
  have b := value_four_twothirds
  have c := value_four_seventhirds
  have k := K_pos (n := 2 / 3) (by norm_num)
  have d : Gi 4 (2 / 3) ≤ 9 / 100 := b.2.trans (by norm_num)
  have e : Kg (2 / 3) ≤ 29 / 100 := by
    rw [Kg_eq]
    exact a.2.trans (by norm_num)
  have f : (27 : ℝ) / 1000 ≤ Gi 4 (7 / 3) := le_trans (by norm_num) c.1
  have m : Kg (2 / 3) * Gi 4 (2 / 3) ≤ 29 / 100 * (9 / 100) :=
    mul_le_mul e d (gi_pos (by norm_num) (by norm_num)).le (by norm_num)
  linarith

/-- Re u₃ < 0 at n = 2/3. -/
theorem two_thirds_neg : (uThree (2 / 3)).re < 0 := two_thirds_re_neg gamma_gap

/-- r at n = 1/3, sixth powers. -/
theorem rFiveThird1_ne : rFiveThird1 ≠ 0 := by
  have h := third_im_neg
  have g : rFiveThird1 < 0 := by
    unfold rFiveThird1
    linarith
  exact g.ne

/-- r at n = 2/3, sixth powers. -/
theorem rFiveThird2_ne : rFiveThird2 ≠ 0 := by
  have h := two_thirds_neg
  have g : rFiveThird2 < 0 := by
    unfold rFiveThird2
    linarith
  exact g.ne

/-- r at n = 1/2, sixth powers. -/
theorem rFiveHalf_ne : rFiveHalf ≠ 0 := by
  have h := half_neg
  have g : 0 < rFiveHalf := by
    unfold rFiveHalf
    linarith
  exact g.ne'

/-- r at n = 1/2, eighth powers. -/
theorem rSevenHalf_ne : rSevenHalf ≠ 0 := by
  have h := half_neg
  have g : rSevenHalf < 0 := by
    unfold rSevenHalf
    linarith
  exact g.ne

/-- The first four of the twenty numbers r. -/
theorem first_four : rFiveThird1 ≠ 0 ∧ rFiveThird2 ≠ 0 ∧ rFiveHalf ≠ 0 ∧ rSevenHalf ≠ 0 :=
  ⟨rFiveThird1_ne, rFiveThird2_ne, rFiveHalf_ne, rSevenHalf_ne⟩

/-- r at n = 1/5, sixth powers. -/
theorem rFiveFifth1_ne : rFiveFifth1 ≠ 0 := by
  have h := fifth1_pos
  have g : 0 < rFiveFifth1 := by
    unfold rFiveFifth1
    linarith
  exact g.ne'

/-- r at n = 2/5, sixth powers. -/
theorem rFiveFifth2_ne : rFiveFifth2 ≠ 0 := by
  have h := fifth2_pos
  have g : 0 < rFiveFifth2 := by
    unfold rFiveFifth2
    linarith
  exact g.ne'

/-- r at n = 3/5, sixth powers. -/
theorem rFiveFifth3_ne : rFiveFifth3 ≠ 0 := by
  have h := fifth3_neg
  have g : 0 < rFiveFifth3 := by
    unfold rFiveFifth3
    linarith
  exact g.ne'

/-- r at n = 4/5, sixth powers. -/
theorem rFiveFifth4_ne : rFiveFifth4 ≠ 0 := by
  have h := fifth4_neg
  have g : 0 < rFiveFifth4 := by
    unfold rFiveFifth4
    linarith
  exact g.ne'

/-- r at n = 1/5, eighth powers. -/
theorem rSevenFifth1_ne : rSevenFifth1 ≠ 0 := by
  have h := fifth1_pos
  have g : rSevenFifth1 < 0 := by
    unfold rSevenFifth1
    linarith
  exact g.ne

/-- r at n = 2/5, eighth powers. -/
theorem rSevenFifth2_ne : rSevenFifth2 ≠ 0 := by
  have h := fifth2_pos
  have g : rSevenFifth2 < 0 := by
    unfold rSevenFifth2
    linarith
  exact g.ne

/-- r at n = 3/5, eighth powers. -/
theorem rSevenFifth3_ne : rSevenFifth3 ≠ 0 := by
  have h := fifth3_neg
  have g : rSevenFifth3 < 0 := by
    unfold rSevenFifth3
    linarith
  exact g.ne

/-- r at n = 4/5, eighth powers. -/
theorem rSevenFifth4_ne : rSevenFifth4 ≠ 0 := by
  have h := fifth4_neg
  have g : rSevenFifth4 < 0 := by
    unfold rSevenFifth4
    linarith
  exact g.ne

/-- The eight numbers r at n = 1/5, …, 4/5. -/
theorem eight_fifths : (rFiveFifth1 ≠ 0 ∧ rFiveFifth2 ≠ 0 ∧ rFiveFifth3 ≠ 0 ∧ rFiveFifth4 ≠ 0) ∧
    rSevenFifth1 ≠ 0 ∧ rSevenFifth2 ≠ 0 ∧ rSevenFifth3 ≠ 0 ∧ rSevenFifth4 ≠ 0 :=
  ⟨⟨rFiveFifth1_ne, rFiveFifth2_ne, rFiveFifth3_ne, rFiveFifth4_ne⟩,
    rSevenFifth1_ne, rSevenFifth2_ne, rSevenFifth3_ne, rSevenFifth4_ne⟩

/-- r at n = 1/7, eighth powers. -/
theorem rSevenSeventh1_ne : rSevenSeventh1 ≠ 0 := by
  have h := seventh1_neg
  have g : 0 < rSevenSeventh1 := by
    unfold rSevenSeventh1
    linarith
  exact g.ne'

/-- r at n = 2/7, eighth powers. -/
theorem rSevenSeventh2_ne : rSevenSeventh2 ≠ 0 := by
  have h := seventh2_neg
  have g : 0 < rSevenSeventh2 := by
    unfold rSevenSeventh2
    linarith
  exact g.ne'

/-- r at n = 3/7, eighth powers. -/
theorem rSevenSeventh3_ne : rSevenSeventh3 ≠ 0 := by
  have h := seventh3_pos
  have g : 0 < rSevenSeventh3 := by
    unfold rSevenSeventh3
    linarith
  exact g.ne'

/-- r at n = 4/7, eighth powers. -/
theorem rSevenSeventh4_ne : rSevenSeventh4 ≠ 0 := by
  have h := seventh4_pos
  have g : 0 < rSevenSeventh4 := by
    unfold rSevenSeventh4
    linarith
  exact g.ne'

/-- r at n = 5/7, eighth powers. -/
theorem rSevenSeventh5_ne : rSevenSeventh5 ≠ 0 := by
  have h := seventh5_neg
  have g : 0 < rSevenSeventh5 := by
    unfold rSevenSeventh5
    linarith
  exact g.ne'

/-- r at n = 6/7, eighth powers. -/
theorem rSevenSeventh6_ne : rSevenSeventh6 ≠ 0 := by
  have h := seventh6_neg
  have g : 0 < rSevenSeventh6 := by
    unfold rSevenSeventh6
    linarith
  exact g.ne'

/-- r at n = 1/3, eighth powers. -/
theorem rSevenThird1_ne : rSevenThird1 ≠ 0 := third1_pos.ne'

/-- r at n = 2/3, eighth powers. -/
theorem rSevenThird2_ne : rSevenThird2 ≠ 0 := third2_pos.ne'

/-- None of the twenty numbers r is zero. -/
theorem all_twenty :
    rFiveFifth1 ≠ 0 ∧ rFiveFifth2 ≠ 0 ∧ rFiveFifth3 ≠ 0 ∧ rFiveFifth4 ≠ 0 ∧ rFiveHalf ≠ 0 ∧
    rFiveThird1 ≠ 0 ∧ rFiveThird2 ≠ 0 ∧ rSevenSeventh1 ≠ 0 ∧ rSevenSeventh2 ≠ 0 ∧
    rSevenSeventh3 ≠ 0 ∧ rSevenSeventh4 ≠ 0 ∧ rSevenSeventh5 ≠ 0 ∧ rSevenSeventh6 ≠ 0 ∧
    rSevenFifth1 ≠ 0 ∧ rSevenFifth2 ≠ 0 ∧ rSevenFifth3 ≠ 0 ∧ rSevenFifth4 ≠ 0 ∧
    rSevenHalf ≠ 0 ∧ rSevenThird1 ≠ 0 ∧ rSevenThird2 ≠ 0 :=
  ⟨rFiveFifth1_ne, rFiveFifth2_ne, rFiveFifth3_ne, rFiveFifth4_ne, rFiveHalf_ne,
    rFiveThird1_ne, rFiveThird2_ne, rSevenSeventh1_ne, rSevenSeventh2_ne, rSevenSeventh3_ne,
    rSevenSeventh4_ne, rSevenSeventh5_ne, rSevenSeventh6_ne, rSevenFifth1_ne, rSevenFifth2_ne,
    rSevenFifth3_ne, rSevenFifth4_ne, rSevenHalf_ne, rSevenThird1_ne, rSevenThird2_ne⟩

end FHTNum
