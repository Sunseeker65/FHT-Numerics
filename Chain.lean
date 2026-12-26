import FHTNumerics.Signs

/-!
# The chain on the axis starts with the known values

`uFive` and `uSeven` are defined through the chain `zeroZ, zeroW, zeroS, oneZ, …`. Here the first
two steps are checked against the closed formulas: the chain gives `uOne` and `uThree`. So the
definition used for the higher orders is the right continuation of the one in `FHT.lean`.
-/

namespace FHTNum
open Set MeasureTheory
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

theorem split_int {n : ℝ} (h0 : 0 < n) (h1 : n < 1) :
    ∫ τ in Ioi (0 : ℝ), 4 * ((Real.exp (-(2 * τ)) * τ ^ n * Ag n τ : ℝ) : ℂ) *
        (rot n ^ 3 * (Bg n τ : ℂ) + rot n * (Cg n τ : ℂ)) =
      4 * rot n ^ 3 * ((intB n : ℝ) : ℂ) +
        4 * rot n * ((intC n : ℝ) : ℂ) := by
  have e : (fun τ : ℝ => 4 * ((Real.exp (-(2 * τ)) * τ ^ n * Ag n τ : ℝ) : ℂ) *
      (rot n ^ 3 * (Bg n τ : ℂ) + rot n * (Cg n τ : ℂ))) =
      fun τ => ((pB n τ : ℝ) : ℂ) * (4 * rot n ^ 3) + ((pC n τ : ℝ) : ℂ) * (4 * rot n) := by
    funext τ
    unfold pB pC
    simp only [Complex.ofReal_mul]
    ring
  have i1 : Integrable (fun τ : ℝ => ((pB n τ : ℝ) : ℂ) * (4 * rot n ^ 3))
      (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.mul_const (Integrable.ofReal (pB_int h0 h1)) _
  have i2 : Integrable (fun τ : ℝ => ((pC n τ : ℝ) : ℂ) * (4 * rot n))
      (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.mul_const (Integrable.ofReal (pC_int h0 h1)) _
  rw [e, integral_add i1 i2, integral_mul_const, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal]
  unfold intB intC
  ring

theorem rotI_eq (n : ℝ) : rotI n = starRingEnd ℂ (rot n) := by
  unfold rot rotI
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem rot_mul_rotI (n : ℝ) : rot n * rotI n = 1 := by
  unfold rot rotI
  rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]

theorem zeroW_eq (n τ : ℝ) : zeroW n τ = -2 * rot n * ((Ag n τ : ℝ) : ℂ) := by
  have g : zeroW n τ = 2 * rot n * ∫ x in Ioi (0 : ℝ),
      ((Real.exp (-(2 * x)) * (τ + x) ^ n : ℝ) : ℂ) * (-1 : ℂ) := rfl
  rw [g, integral_mul_const, integral_complex_ofReal]
  unfold Ag
  ring

theorem zeroW_conj (n : ℝ) : starRingEnd ℂ (zeroW n 0) = -2 * rotI n * ((Kg n : ℝ) : ℂ) := by
  rw [zeroW_eq, A_zero, rotI_eq, map_mul, map_mul, map_neg, Complex.conj_ofReal, map_ofNat]

theorem zeroS_eq (n τ : ℝ) :
    zeroS n τ = -2 * (rotI n * ((Cg n τ : ℝ) : ℂ) + rot n * ((Bg n τ : ℝ) : ℂ)) := by
  have g : zeroS n τ = ((Real.exp (-(2 * τ)) : ℝ) : ℂ) * (starRingEnd ℂ (zeroW n 0) +
      2 * rot n * ∫ y in (0 : ℝ)..τ, ((Real.exp (2 * y) * y ^ n : ℝ) : ℂ) * (-1 : ℂ)) := rfl
  rw [g, zeroW_conj, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  unfold Cg Bg
  rw [Complex.ofReal_mul, Complex.ofReal_mul]
  ring

theorem oneZ_eq (n τ : ℝ) : oneZ n τ =
    2 * rot n * ((Ag n τ : ℝ) : ℂ) *
      (rotI n * ((Cg n τ : ℝ) : ℂ) + rot n * ((Bg n τ : ℝ) : ℂ)) := by
  have g : oneZ n τ = zeroW n τ * zeroS n τ / 2 := rfl
  rw [g, zeroW_eq, zeroS_eq]
  ring

/-- The first step of the chain gives u₁. -/
theorem chain_one (n : ℝ) : zeroW n 0 = uOne n := by
  rw [zeroW_eq, A_zero]
  rfl

/-- The second step of the chain gives u₃. -/
theorem chain_three {n : ℝ} (h0 : 0 < n) (h1 : n < 1) : oneW n 0 = uThree n := by
  have g : oneW n 0 = 2 * rot n * ∫ x in Ioi (0 : ℝ),
      ((Real.exp (-(2 * x)) * (0 + x) ^ n : ℝ) : ℂ) * oneZ n (0 + x) := rfl
  have f : (fun x : ℝ => 2 * rot n *
      (((Real.exp (-(2 * x)) * (0 + x) ^ n : ℝ) : ℂ) * oneZ n (0 + x))) =
      fun τ : ℝ => 4 * ((Real.exp (-(2 * τ)) * τ ^ n * Ag n τ : ℝ) : ℂ) *
        (rot n ^ 3 * ((Bg n τ : ℝ) : ℂ) + rot n * ((Cg n τ : ℝ) : ℂ)) := by
    funext x
    have r := rot_mul_rotI n
    rw [zero_add, oneZ_eq, Complex.ofReal_mul (Real.exp (-(2 * x)) * x ^ n) (Ag n x)]
    linear_combination (4 * rot n * ((Real.exp (-(2 * x)) * x ^ n : ℝ) : ℂ) *
      ((Ag n x : ℝ) : ℂ) * ((Cg n x : ℝ) : ℂ)) * r
  rw [g, ← integral_const_mul, f]
  exact split_int h0 h1

end FHTNum
