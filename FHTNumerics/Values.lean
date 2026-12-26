import FHTNumerics.Series

/-!
# Values of G(c, a), six digits

Every theorem here is one call of `gi_box`: the cut T = v^b, the number of terms and the two rational
bounds are chosen, the kernel checks the two finite sums.
-/

namespace FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-- G(2, 1/3) = K₀ at n = 1/3 (An = 432α). -/
theorem value_two_third :
    (354379 / 1000000 : ℝ) ≤ Gi 2 (1 / 3) ∧ Gi 2 (1 / 3) ≤ 354380 / 1000000 := by
  have h := gi_box (c := 2) (v := 2) (k := 1) (b := 3) 60 (354379 / 1000000)
    (354380 / 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

/-- G(2, 1/2) = K₀ at n = 1/2. -/
theorem value_two_half :
    (313328 / 1000000 : ℝ) ≤ Gi 2 (1 / 2) ∧ Gi 2 (1 / 2) ≤ 313329 / 1000000 := by
  have h := gi_box (c := 2) (v := 3) (k := 1) (b := 2) 65 (313328 / 1000000)
    (313329 / 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

/-- G(2, 2/3) = K₀ at n = 2/3 (An = 67.5α). -/
theorem value_two_twothirds :
    (284346 / 1000000 : ℝ) ≤ Gi 2 (2 / 3) ∧ Gi 2 (2 / 3) ≤ 284348 / 1000000 := by
  have h := gi_box (c := 2) (v := 2) (k := 2) (b := 3) 60 (284346 / 1000000)
    (284348 / 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

/-- G(4, 2/3). -/
theorem value_four_twothirds :
    (89563 / 1000000 : ℝ) ≤ Gi 4 (2 / 3) ∧ Gi 4 (2 / 3) ≤ 89564 / 1000000 := by
  have h := gi_box (c := 4) (v := 2) (k := 2) (b := 3) 110 (89563 / 1000000)
    (89564 / 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

/-- G(4, 7/3). -/
theorem value_four_seventhirds :
    (27345 / 1000000 : ℝ) ≤ Gi 4 (7 / 3) ∧ Gi 4 (7 / 3) ≤ 27346 / 1000000 := by
  have h := gi_box (c := 4) (v := 2) (k := 7) (b := 3) 110 (27345 / 1000000)
    (27346 / 1000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

end FHTNum
