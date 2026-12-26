import FHTNumerics.Signs
import FHTNumerics.Values

/-!
# Results: the first four numbers r are not zero

p = 5 are the sixth powers of the masses, p = 7 the eighth powers, n = 1/3, 1/2, 2/3 are the ratios
An = 432α, 180α, 67.5α. The remaining sixteen numbers need the signs of u₅ and u₇.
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

end FHTNum
