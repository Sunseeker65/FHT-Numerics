import FHTNumerics.Definitions

/-!
# Bounds and integrability of A, B, C

Most of this file is copied from `FHTN605SignAt432` and `FHTN608AbelIsU3` of `FHT.lean`. New are the
monotonicity of A (`A_mono`), from which its measurability follows without complex analysis, and
the integrals `Gi c a = ∫₀^∞ e^(−c y) y^a dy`.
-/

namespace FHTNum
open Set MeasureTheory
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-! ### Integrals of polynomials times e^(−r t) -/

/-- ∫₀^∞ t^k e^(−r t) dt = k! / r^(k+1). -/
theorem gamr (k : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(r * t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-(r * t)) = (k.factorial : ℝ) / r ^ (k + 1) := by
  have e : EqOn (fun t : ℝ => t ^ ((k : ℝ) + 1 - 1) * Real.exp (-(r * t)))
      (fun t : ℝ => t ^ k * Real.exp (-(r * t))) (Ioi 0) := by
    intro t ht
    show t ^ ((k : ℝ) + 1 - 1) * Real.exp (-(r * t)) = t ^ k * Real.exp (-(r * t))
    rw [show ((k : ℝ) + 1 - 1) = (k : ℝ) by ring, Real.rpow_natCast]
  have e' : EqOn (fun x : ℝ => x ^ (k : ℝ) * Real.exp (-r * x ^ (1 : ℝ)))
      (fun t : ℝ => t ^ k * Real.exp (-(r * t))) (Ioi 0) := by
    intro t ht
    show t ^ (k : ℝ) * Real.exp (-r * t ^ (1 : ℝ)) = t ^ k * Real.exp (-(r * t))
    rw [Real.rpow_one, Real.rpow_natCast, neg_mul]
  have hi0 : IntegrableOn (fun x : ℝ => x ^ (k : ℝ) * Real.exp (-r * x ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by have := k.cast_nonneg (α := ℝ); linarith)
      (by norm_num) hr
  refine ⟨hi0.congr_fun e' measurableSet_Ioi, ?_⟩
  rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr,
    Real.Gamma_nat_eq_factorial, show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) from (Nat.cast_succ k).symm, Real.rpow_natCast, one_div_pow]
  ring

/-- ∫₀^∞ (p₀ + p₁ t) e^(−r t) dt = p₀/r + p₁/r². -/
theorem lin0 (p0 p1 : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => (p0 + p1 * t) * Real.exp (-(r * t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (p0 + p1 * t) * Real.exp (-(r * t)) = p0 / r + p1 / r ^ 2 := by
  obtain ⟨i0, v0⟩ := gamr 0 hr
  obtain ⟨i1, v1⟩ := gamr 1 hr
  have w0 : ∫ t in Ioi (0 : ℝ), t ^ 0 * Real.exp (-(r * t)) = 1 / r := by
    rw [v0]; norm_num [Nat.factorial]
  have w1 : ∫ t in Ioi (0 : ℝ), t ^ 1 * Real.exp (-(r * t)) = 1 / r ^ 2 := by
    rw [v1]; norm_num [Nat.factorial]
  have j0 : IntegrableOn (fun t : ℝ => p0 * (t ^ 0 * Real.exp (-(r * t)))) (Ioi 0) :=
    Integrable.const_mul i0 p0
  have j1 : IntegrableOn (fun t : ℝ => p1 * (t ^ 1 * Real.exp (-(r * t)))) (Ioi 0) :=
    Integrable.const_mul i1 p1
  have j01 : IntegrableOn (fun t : ℝ => p0 * (t ^ 0 * Real.exp (-(r * t))) +
      p1 * (t ^ 1 * Real.exp (-(r * t)))) (Ioi 0) := Integrable.add j0 j1
  have ef : (fun t : ℝ => (p0 + p1 * t) * Real.exp (-(r * t))) =
      fun t : ℝ => p0 * (t ^ 0 * Real.exp (-(r * t))) + p1 * (t ^ 1 * Real.exp (-(r * t))) := by
    funext t; ring
  refine ⟨by rw [ef]; exact j01, ?_⟩
  rw [ef, integral_add j0 j1, integral_const_mul, integral_const_mul, w0, w1]
  ring

/-! ### The integrals G(c, a) -/

/-- G(c, a) = ∫₀^∞ e^(−c y) y^a dy. -/
noncomputable def Gi (c a : ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), Real.exp (-(c * y)) * y ^ a

theorem Kg_eq (n : ℝ) : Kg n = Gi 2 n := rfl

theorem gi_int {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    IntegrableOn (fun y : ℝ => Real.exp (-(c * y)) * y ^ a) (Ioi 0) := by
  have h : IntegrableOn (fun x : ℝ => x ^ a * Real.exp (-c * x ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) (by norm_num) hc
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  show x ^ a * Real.exp (-c * x ^ (1 : ℝ)) = Real.exp (-(c * x)) * x ^ a
  rw [Real.rpow_one, neg_mul]
  exact mul_comm _ _

theorem gi_eq {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) :
    Gi c a = (1 / c) ^ (a + 1) * Real.Gamma (a + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := a + 1) (r := c) (by linarith) hc
  rw [← h]
  unfold Gi
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  show Real.exp (-(c * x)) * x ^ a = x ^ (a + 1 - 1) * Real.exp (-(c * x))
  rw [add_sub_cancel_right]
  exact mul_comm _ _

theorem gi_pos {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) : 0 < Gi c a := by
  rw [gi_eq hc ha]
  exact mul_pos (Real.rpow_pos_of_pos (one_div_pos.2 hc) _) (Real.Gamma_pos_of_pos (by linarith))

/-- G(4, a) = 2^(−(a+1)) G(2, a). -/
theorem gi_half {a : ℝ} (ha : 0 ≤ a) : Gi 4 a = (1 / 2) ^ (a + 1) * Gi 2 a := by
  have e : (1 / 4 : ℝ) ^ (a + 1) = (1 / 2 : ℝ) ^ (a + 1) * (1 / 2 : ℝ) ^ (a + 1) := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [gi_eq (by norm_num) ha, gi_eq (by norm_num) ha, e]
  ring

/-- For a < 1 the factor is larger than 1/4. -/
theorem gi_quarter {a : ℝ} (ha : 0 ≤ a) (h1 : a < 1) : Gi 2 a / 4 < Gi 4 a := by
  have p : (1 / 2 : ℝ) ^ ((2 : ℕ) : ℝ) < (1 / 2 : ℝ) ^ (a + 1) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by push_cast; linarith)
  have q : (1 / 2 : ℝ) ^ ((2 : ℕ) : ℝ) = 1 / 4 := by
    rw [Real.rpow_natCast]
    norm_num
  rw [q] at p
  have g := gi_pos (c := 2) (a := a) (by norm_num) ha
  rw [gi_half ha]
  have s := mul_lt_mul_of_pos_right p g
  linarith

/-! ### Bounds for A, B, C -/

theorem powI_cont {n : ℝ} (h0 : 0 < n) : Continuous fun y : ℝ => Real.exp (2 * y) * y ^ n :=
  Continuous.mul (by fun_prop) (Real.continuous_rpow_const h0.le)

theorem B_cont {n : ℝ} (h0 : 0 < n) : Continuous (Bg n) := by
  have c : Continuous fun τ : ℝ => ∫ y in (0 : ℝ)..τ, Real.exp (2 * y) * y ^ n :=
    intervalIntegral.continuous_primitive (fun a b => (powI_cont h0).intervalIntegrable a b) 0
  exact (Real.continuous_exp.comp (by fun_prop : Continuous fun τ : ℝ => -(2 * τ))).mul c

theorem C_cont (n : ℝ) : Continuous (Cg n) :=
  (Real.continuous_exp.comp (by fun_prop : Continuous fun τ : ℝ => -(2 * τ))).mul continuous_const

theorem rpow_le {n y : ℝ} (h0 : 0 < n) (h1 : n < 1) (hy : 0 ≤ y) : y ^ n ≤ 1 + y := by
  by_cases h : y ≤ 1
  · have := Real.rpow_le_one hy h h0.le
    linarith
  · have h' : 1 ≤ y := (not_le.mp h).le
    have := Real.rpow_le_rpow_of_exponent_le h' h1.le
    rw [Real.rpow_one] at this
    linarith

theorem A_nonneg {n τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ Ag n τ :=
  setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [(mem_Ioi.mp hx).le]) _)

theorem A_le {n τ : ℝ} (h0 : 0 < n) (h1 : n < 1) (hτ : 0 ≤ τ) : Ag n τ ≤ 1 + τ := by
  obtain ⟨i, v⟩ := lin0 (1 + τ) 1 (r := 2) (by norm_num)
  have hf : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x : ℝ => Real.exp (-(2 * x)) * (τ + x) ^ n :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith [(mem_Ioi.mp hx).le]) _)
  have hg : (fun x : ℝ => Real.exp (-(2 * x)) * (τ + x) ^ n) ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun x : ℝ => (1 + τ + 1 * x) * Real.exp (-(2 * x)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => by
      have x0 : 0 ≤ x := (mem_Ioi.mp hx).le
      have r := rpow_le h0 h1 (by linarith : 0 ≤ τ + x)
      have ep := Real.exp_pos (-(2 * x))
      show Real.exp (-(2 * x)) * (τ + x) ^ n ≤ (1 + τ + 1 * x) * Real.exp (-(2 * x))
      nlinarith
  have hle := integral_mono_of_nonneg hf i hg
  rw [v] at hle
  unfold Ag
  linarith

theorem B_nonneg {n τ : ℝ} (h0 : 0 < n) (hτ : 0 ≤ τ) : 0 ≤ Bg n τ := by
  unfold Bg
  refine mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hτ fun y hy => ?_)
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.1 _)

theorem B_le {n τ : ℝ} (h0 : 0 < n) (h1 : n < 1) (hτ : 0 ≤ τ) : Bg n τ ≤ τ * (1 + τ) := by
  have hi : ∫ y in (0 : ℝ)..τ, Real.exp (2 * y) * y ^ n ≤
      ∫ y in (0 : ℝ)..τ, Real.exp (2 * τ) * (1 + τ) :=
    intervalIntegral.integral_mono_on hτ ((powI_cont h0).intervalIntegrable 0 τ)
      (continuous_const.intervalIntegrable 0 τ) fun y hy => by
        have e1 : Real.exp (2 * y) ≤ Real.exp (2 * τ) := Real.exp_le_exp.2 (by linarith [hy.2])
        have r := rpow_le h0 h1 hy.1
        have r0 := Real.rpow_nonneg hy.1 n
        have ep := Real.exp_pos (2 * y)
        exact mul_le_mul e1 (by linarith [hy.2]) r0 (Real.exp_pos _).le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
  unfold Bg
  have ee : Real.exp (-(2 * τ)) * Real.exp (2 * τ) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have ep := Real.exp_pos (-(2 * τ))
  calc Real.exp (-(2 * τ)) * ∫ y in (0 : ℝ)..τ, Real.exp (2 * y) * y ^ n
      ≤ Real.exp (-(2 * τ)) * (τ * (Real.exp (2 * τ) * (1 + τ))) :=
        mul_le_mul_of_nonneg_left hi ep.le
    _ = Real.exp (-(2 * τ)) * Real.exp (2 * τ) * (τ * (1 + τ)) := by ring
    _ = τ * (1 + τ) := by rw [ee, one_mul]

theorem K_nonneg (n : ℝ) : 0 ≤ Kg n :=
  setIntegral_nonneg measurableSet_Ioi fun y hy =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp hy).le _)

theorem C_nonneg (n τ : ℝ) : 0 ≤ Cg n τ := mul_nonneg (Real.exp_pos _).le (K_nonneg n)

theorem C_le {n τ : ℝ} (hτ : 0 ≤ τ) : Cg n τ ≤ Kg n := by
  unfold Cg
  have e : Real.exp (-(2 * τ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have := K_nonneg n
  nlinarith

theorem far_int {n τ : ℝ} (h0 : 0 < n) (h1 : n < 1) (hτ : 0 ≤ τ) :
    IntegrableOn (fun x : ℝ => Real.exp (-(2 * x)) * (τ + x) ^ n) (Ioi 0) := by
  have c : Continuous fun x : ℝ => Real.exp (-(2 * x)) * (τ + x) ^ n :=
    Continuous.mul (by fun_prop)
      ((Real.continuous_rpow_const h0.le).comp (continuous_const.add continuous_id))
  refine Integrable.mono' (lin0 (1 + τ) 1 (r := 2) (by norm_num)).1 c.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
  have x0 : 0 ≤ x := (mem_Ioi.mp hx).le
  have s0 : 0 ≤ τ + x := by linarith
  have r := rpow_le h0 h1 s0
  have r0 := Real.rpow_nonneg s0 n
  have ep := Real.exp_pos (-(2 * x))
  show ‖Real.exp (-(2 * x)) * (τ + x) ^ n‖ ≤ (1 + τ + 1 * x) * Real.exp (-(2 * x))
  rw [Real.norm_of_nonneg (mul_nonneg ep.le r0)]
  nlinarith

/-- A grows. -/
theorem A_mono {n s t : ℝ} (h0 : 0 < n) (h1 : n < 1) (hs : 0 ≤ s) (hst : s ≤ t) :
    Ag n s ≤ Ag n t := by
  unfold Ag
  refine setIntegral_mono_on (far_int h0 h1 hs) (far_int h0 h1 (hs.trans hst)) measurableSet_Ioi
    fun x hx => ?_
  have x0 : 0 < x := mem_Ioi.mp hx
  show Real.exp (-(2 * x)) * (s + x) ^ n ≤ Real.exp (-(2 * x)) * (t + x) ^ n
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) h0.le)
    (Real.exp_pos _).le

theorem A_zero (n : ℝ) : Ag n 0 = Kg n := by
  unfold Ag Kg
  simp only [zero_add]

/-- A(τ) ≥ K₀. -/
theorem A_ge {n τ : ℝ} (h0 : 0 < n) (h1 : n < 1) (hτ : 0 ≤ τ) : Kg n ≤ Ag n τ := by
  rw [← A_zero n]
  exact A_mono h0 h1 le_rfl hτ

theorem A_meas {n : ℝ} (h0 : 0 < n) (h1 : n < 1) :
    AEStronglyMeasurable (Ag n) (volume.restrict (Ioi (0 : ℝ))) := by
  have m : MonotoneOn (Ag n) (Ioi 0) := fun s hs t ht hst => A_mono h0 h1 (mem_Ioi.mp hs).le hst
  exact (aemeasurable_restrict_of_monotoneOn measurableSet_Ioi m).aestronglyMeasurable

/-! ### The two integrands -/

theorem quart_int : IntegrableOn (fun t : ℝ => (1 + t) ^ 4 * Real.exp (-(2 * t))) (Ioi 0) := by
  have hr : (0 : ℝ) < 2 := two_pos
  have e : (fun t : ℝ => (1 + t) ^ 4 * Real.exp (-(2 * t))) =
      fun t => t ^ 0 * Real.exp (-(2 * t)) + 4 * (t ^ 1 * Real.exp (-(2 * t))) +
        6 * (t ^ 2 * Real.exp (-(2 * t))) + 4 * (t ^ 3 * Real.exp (-(2 * t))) +
        t ^ 4 * Real.exp (-(2 * t)) := by
    funext t
    ring
  rw [e]
  have i0 : Integrable (fun t : ℝ => t ^ 0 * Real.exp (-(2 * t)))
      (volume.restrict (Ioi (0 : ℝ))) := (gamr 0 hr).1
  have i1 : Integrable (fun t : ℝ => 4 * (t ^ 1 * Real.exp (-(2 * t))))
      (volume.restrict (Ioi (0 : ℝ))) := Integrable.const_mul (gamr 1 hr).1 4
  have i2 : Integrable (fun t : ℝ => 6 * (t ^ 2 * Real.exp (-(2 * t))))
      (volume.restrict (Ioi (0 : ℝ))) := Integrable.const_mul (gamr 2 hr).1 6
  have i3 : Integrable (fun t : ℝ => 4 * (t ^ 3 * Real.exp (-(2 * t))))
      (volume.restrict (Ioi (0 : ℝ))) := Integrable.const_mul (gamr 3 hr).1 4
  have i4 : Integrable (fun t : ℝ => t ^ 4 * Real.exp (-(2 * t)))
      (volume.restrict (Ioi (0 : ℝ))) := (gamr 4 hr).1
  exact (((i0.add i1).add i2).add i3).add i4

theorem rp_cont {n : ℝ} (h0 : 0 < n) : Continuous fun τ : ℝ => Real.exp (-(2 * τ)) * τ ^ n :=
  Continuous.mul (by fun_prop) (Real.continuous_rpow_const h0.le)

theorem pB_int {n : ℝ} (h0 : 0 < n) (h1 : n < 1) : IntegrableOn (pB n) (Ioi 0) := by
  have hc : AEStronglyMeasurable
      (fun τ : ℝ => Real.exp (-(2 * τ)) * τ ^ n * Ag n τ * Bg n τ)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((rp_cont h0).aestronglyMeasurable.mul (A_meas h0 h1)).mul (B_cont h0).aestronglyMeasurable
  refine Integrable.mono' quart_int hc
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => ?_)
  have τ0 : 0 ≤ τ := (mem_Ioi.mp hτ).le
  have r := rpow_le h0 h1 τ0
  have r0 := Real.rpow_nonneg τ0 n
  have a := A_le h0 h1 τ0
  have a0 := A_nonneg (n := n) τ0
  have b := B_le h0 h1 τ0
  have b0 := B_nonneg h0 τ0
  have ep := Real.exp_pos (-(2 * τ))
  have p0 : 0 ≤ pB n τ := mul_nonneg (mul_nonneg (mul_nonneg ep.le r0) a0) b0
  rw [Real.norm_of_nonneg p0]
  have s1 : τ ^ n * Ag n τ ≤ (1 + τ) * (1 + τ) := mul_le_mul r a a0 (by linarith)
  have s2 : τ ^ n * Ag n τ * Bg n τ ≤ (1 + τ) * (1 + τ) * (τ * (1 + τ)) :=
    mul_le_mul s1 b b0 (mul_nonneg (by linarith) (by linarith))
  have s3 : (1 + τ) * (1 + τ) * (τ * (1 + τ)) ≤ (1 + τ) ^ 4 := by
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + τ) 3]
  show pB n τ ≤ (1 + τ) ^ 4 * Real.exp (-(2 * τ))
  unfold pB
  calc Real.exp (-(2 * τ)) * τ ^ n * Ag n τ * Bg n τ
      = Real.exp (-(2 * τ)) * (τ ^ n * Ag n τ * Bg n τ) := by ring
    _ ≤ Real.exp (-(2 * τ)) * (1 + τ) ^ 4 := mul_le_mul_of_nonneg_left (s2.trans s3) ep.le
    _ = (1 + τ) ^ 4 * Real.exp (-(2 * τ)) := by ring

theorem pC_int {n : ℝ} (h0 : 0 < n) (h1 : n < 1) : IntegrableOn (pC n) (Ioi 0) := by
  have hc : AEStronglyMeasurable
      (fun τ : ℝ => Real.exp (-(2 * τ)) * τ ^ n * Ag n τ * Cg n τ)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((rp_cont h0).aestronglyMeasurable.mul (A_meas h0 h1)).mul (C_cont n).aestronglyMeasurable
  refine Integrable.mono' (Integrable.const_mul quart_int (Kg n))
    hc
    (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ => ?_)
  have τ0 : 0 ≤ τ := (mem_Ioi.mp hτ).le
  have r := rpow_le h0 h1 τ0
  have r0 := Real.rpow_nonneg τ0 n
  have a := A_le h0 h1 τ0
  have a0 := A_nonneg (n := n) τ0
  have c := C_le (n := n) τ0
  have c0 := C_nonneg n τ
  have k0 := K_nonneg n
  have ep := Real.exp_pos (-(2 * τ))
  have p0 : 0 ≤ pC n τ := mul_nonneg (mul_nonneg (mul_nonneg ep.le r0) a0) c0
  rw [Real.norm_of_nonneg p0]
  have s1 : τ ^ n * Ag n τ ≤ (1 + τ) * (1 + τ) := mul_le_mul r a a0 (by linarith)
  have s2 : τ ^ n * Ag n τ * Cg n τ ≤ (1 + τ) * (1 + τ) * Kg n :=
    mul_le_mul s1 c c0 (mul_nonneg (by linarith) (by linarith))
  have s3 : (1 + τ) * (1 + τ) ≤ (1 + τ) ^ 4 := by
    nlinarith [mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + τ) 2)
      (by nlinarith : (0 : ℝ) ≤ τ ^ 2 + 2 * τ)]
  have s4 : (1 + τ) * (1 + τ) * Kg n ≤ (1 + τ) ^ 4 * Kg n := mul_le_mul_of_nonneg_right s3 k0
  show pC n τ ≤ Kg n * ((1 + τ) ^ 4 * Real.exp (-(2 * τ)))
  unfold pC
  calc Real.exp (-(2 * τ)) * τ ^ n * Ag n τ * Cg n τ
      = Real.exp (-(2 * τ)) * (τ ^ n * Ag n τ * Cg n τ) := by ring
    _ ≤ Real.exp (-(2 * τ)) * ((1 + τ) ^ 4 * Kg n) := mul_le_mul_of_nonneg_left (s2.trans s4) ep.le
    _ = Kg n * ((1 + τ) ^ 4 * Real.exp (-(2 * τ))) := by ring

end FHTNum
