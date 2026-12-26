import FHTNumerics.Series

/-!
# Measurement: fifty digits

The same value with 450 terms and the cut T = 64.
-/

namespace FHTNum
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-- K₀ at n = 1/3 to fifty digits. -/
theorem digits_fifty :
    (354379154012768787808662929422531588710264578100155 / 10 ^ 51 : ℝ) ≤ Gi 2 (1 / 3) ∧
      Gi 2 (1 / 3) ≤ 354379154012768787808662929422531588710264578100156 / 10 ^ 51 := by
  have h := gi_box (c := 2) (v := 4) (k := 1) (b := 3) 450
    (354379154012768787808662929422531588710264578100155 / 10 ^ 51)
    (354379154012768787808662929422531588710264578100156 / 10 ^ 51)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  push_cast at h
  exact h

end FHTNum
