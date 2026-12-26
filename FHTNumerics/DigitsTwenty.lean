import FHTNumerics.Series

/-!
# Measurement: twenty digits

The same value as `value_two_third` with 200 terms and the cut T = 27. The build time of this
module, compared with `FHTNumerics.Values`, shows what more accuracy costs.
-/

namespace FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-- K₀ at n = 1/3 to twenty digits. -/
theorem digits_twenty :
    (354379154012768787808 / 10 ^ 21 : ℝ) ≤ Gi 2 (1 / 3) ∧
      Gi 2 (1 / 3) ≤ 354379154012768787809 / 10 ^ 21 := by
  have h := gi_box (c := 2) (v := 3) (k := 1) (b := 3) 200
    (354379154012768787808 / 10 ^ 21)
    (354379154012768787809 / 10 ^ 21)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

end FHTNum
