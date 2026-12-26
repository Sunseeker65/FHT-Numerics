import FHTNumerics.Bounds

/-!
# Signs of u₃ and of the form at n = 1/2

`uThree` in terms of the two real integrals I₁ = `intB` and I₂ = `intC`, and the inequalities that
decide the signs. For n = 1/3 and n = 1/2 no number is needed. For n = 2/3 one inequality between
values of the Gamma function remains (`cross`); it is checked in `FHTNumerics.Values`.
-/

namespace FHTNum
open Set MeasureTheory
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-! ### The phases (copied from N608) -/

theorem exp_negI (x : ℝ) :
    Complex.exp (-((x : ℝ) : ℂ) * Complex.I) = (⟨Real.cos x, -Real.sin x⟩ : ℂ) := by
  apply Complex.ext
  · rw [Complex.exp_re]
    simp
  · rw [Complex.exp_im]
    simp

theorem rot_pow3 (n : ℝ) :
    rot n ^ 3 = Complex.exp (-(((3 * (Real.pi * n / 2)) : ℝ) : ℂ) * Complex.I) := by
  rw [rot, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem rot_form (n : ℝ) :
    rot n = (⟨Real.cos (Real.pi * n / 2), -Real.sin (Real.pi * n / 2)⟩ : ℂ) :=
  exp_negI _

theorem rot3_form (n : ℝ) :
    rot n ^ 3 = (⟨Real.cos (3 * (Real.pi * n / 2)), -Real.sin (3 * (Real.pi * n / 2))⟩ : ℂ) :=
  (rot_pow3 n).trans (exp_negI _)

theorem uOne_re (n : ℝ) : (uOne n).re = -(2 * Real.cos (Real.pi * n / 2) * Kg n) := by
  unfold uOne
  rw [rot_form]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem uOne_im (n : ℝ) : (uOne n).im = 2 * Real.sin (Real.pi * n / 2) * Kg n := by
  unfold uOne
  rw [rot_form]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem uThree_re (n : ℝ) :
    (uThree n).re = 4 * Real.cos (3 * (Real.pi * n / 2)) * intB n +
      4 * Real.cos (Real.pi * n / 2) * intC n := by
  unfold uThree
  rw [rot3_form, rot_form]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem uThree_im (n : ℝ) :
    (uThree n).im = -(4 * Real.sin (3 * (Real.pi * n / 2)) * intB n +
      4 * Real.sin (Real.pi * n / 2) * intC n) := by
  unfold uThree
  rw [rot3_form, rot_form]
  simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### Lower bounds for I₁ and I₂ -/

theorem K_pos {n : ℝ} (h0 : 0 < n) : 0 < Kg n := by
  rw [Kg_eq]
  exact gi_pos (by norm_num) h0.le

theorem intB_nonneg {n : ℝ} (h0 : 0 < n) : 0 ≤ intB n := by
  unfold intB
  refine setIntegral_nonneg measurableSet_Ioi fun τ hτ => ?_
  have τ0 : 0 ≤ τ := (mem_Ioi.mp hτ).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg τ0 _))
    (A_nonneg τ0)) (B_nonneg h0 τ0)

theorem exp_four (τ : ℝ) :
    Real.exp (-(4 * τ)) = Real.exp (-(2 * τ)) * Real.exp (-(2 * τ)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- I₂ ≥ K₀² G(4, n), because A ≥ K₀. -/
theorem intC_low {n : ℝ} (h0 : 0 < n) (h1 : n < 1) : Kg n ^ 2 * Gi 4 n ≤ intC n := by
  unfold Gi intC
  rw [← integral_const_mul]
  refine setIntegral_mono_on (Integrable.const_mul (gi_int (by norm_num) h0.le) _) (pC_int h0 h1)
    measurableSet_Ioi fun τ hτ => ?_
  have τ0 : 0 ≤ τ := (mem_Ioi.mp hτ).le
  have a := A_ge h0 h1 τ0
  have f0 : 0 ≤ Real.exp (-(2 * τ)) * τ ^ n * (Real.exp (-(2 * τ)) * Kg n) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg τ0 _))
      (mul_nonneg (Real.exp_pos _).le (K_nonneg n))
  have m := mul_le_mul_of_nonneg_left a f0
  show Kg n ^ 2 * (Real.exp (-(4 * τ)) * τ ^ n) ≤ pC n τ
  unfold pC Cg
  rw [exp_four]
  linarith

/-- I₂ > K₀³ / 4 for 0 < n < 1. -/
theorem intC_gt {n : ℝ} (h0 : 0 < n) (h1 : n < 1) : Kg n ^ 3 / 4 < intC n := by
  have q := gi_quarter h0.le h1
  rw [← Kg_eq] at q
  have k := K_pos h0
  have m := mul_lt_mul_of_pos_left q (pow_pos k 2)
  have c := intC_low h0 h1
  linarith

theorem intC_pos {n : ℝ} (h0 : 0 < n) (h1 : n < 1) : 0 < intC n := by
  have k := pow_pos (K_pos h0) 3
  have c := intC_gt h0 h1
  linarith

/-! ### n = 1/3 and n = 1/2: no number is needed -/

/-- Im u₃ < 0 at n = 1/3. -/
theorem third_im_neg : (uThree (1 / 3)).im < 0 := by
  rw [uThree_im, show 3 * (Real.pi * (1 / 3) / 2) = Real.pi / 2 by ring,
    show Real.pi * (1 / 3) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_two, Real.sin_pi_div_six]
  have b := intB_nonneg (n := 1 / 3) (by norm_num)
  have c := intC_pos (n := 1 / 3) (by norm_num) (by norm_num)
  linarith

theorem half_value : halfForm (1 / 2) =
    16 * Kg (1 / 2) ^ 4 - 64 * Kg (1 / 2) * intC (1 / 2) := by
  have s2 : (Real.sqrt 2 / 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold halfForm
  rw [uOne_re, uOne_im, uThree_re, uThree_im,
    show 3 * (Real.pi * (1 / 2) / 2) = Real.pi - Real.pi / 4 by ring,
    show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  generalize Real.sqrt 2 / 2 = c at s2 ⊢
  linear_combination (64 * Kg (1 / 2) ^ 4 * (c ^ 2 + 1 / 2) -
    128 * Kg (1 / 2) * intC (1 / 2)) * s2

/-- |u₁|⁴ + 8 Re (u₁ ū₃) < 0 at n = 1/2. -/
theorem half_neg : halfForm (1 / 2) < 0 := by
  rw [half_value]
  have k := K_pos (n := 1 / 2) (by norm_num)
  have c := intC_gt (n := 1 / 2) (by norm_num) (by norm_num)
  have m := mul_lt_mul_of_pos_left c k
  linarith

/-! ### The comparison for n = 2/3 -/

/-- B(τ) ≥ e^(−2τ) τ^(n+1) / (n+1). -/
theorem B_low {n τ : ℝ} (h0 : 0 < n) (hτ : 0 ≤ τ) :
    Real.exp (-(2 * τ)) * (τ ^ (n + 1) / (n + 1)) ≤ Bg n τ := by
  have v : ∫ y in (0 : ℝ)..τ, y ^ n = τ ^ (n + 1) / (n + 1) := by
    have n1 : (-1 : ℝ) < n := by linarith
    have n2 : n + 1 ≠ 0 := by
      have h : 0 < n + 1 := by linarith
      exact h.ne'
    rw [integral_rpow (Or.inl n1), Real.zero_rpow n2, sub_zero]
  have m : ∫ y in (0 : ℝ)..τ, y ^ n ≤ ∫ y in (0 : ℝ)..τ, Real.exp (2 * y) * y ^ n := by
    refine intervalIntegral.integral_mono_on hτ
      ((Real.continuous_rpow_const h0.le).intervalIntegrable 0 τ)
      ((powI_cont h0).intervalIntegrable 0 τ) fun y hy => ?_
    have e : 1 ≤ Real.exp (2 * y) := Real.one_le_exp (by linarith [hy.1])
    exact le_mul_of_one_le_left (Real.rpow_nonneg hy.1 _) e
  rw [v] at m
  unfold Bg
  exact mul_le_mul_of_nonneg_left m (Real.exp_pos _).le

/-- 2 I₁ > I₂ if 2 G(4, 2n+1) / (n+1) > K₀ G(4, n). The function 2 τ^(n+1)/(n+1) − K₀ changes its
sign once, from minus to plus, and A grows. -/
theorem cross {n : ℝ} (h0 : 0 < n) (h1 : n < 1)
    (hS : Kg n * Gi 4 n < 2 / (n + 1) * Gi 4 (2 * n + 1)) : intC n < 2 * intB n := by
  have N0 : 0 < n + 1 := by linarith
  have k := K_pos h0
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (Kg n * (n + 1) / 2) ^ (n + 1)⁻¹ := ⟨_, rfl⟩
  have b0 : 0 ≤ Kg n * (n + 1) / 2 := by positivity
  have σ0 : 0 ≤ σ := by
    rw [hσ]
    exact Real.rpow_nonneg b0 _
  have σp : σ ^ (n + 1) = Kg n * (n + 1) / 2 := by
    rw [hσ]
    exact Real.rpow_inv_rpow b0 N0.ne'
  have σk : 2 / (n + 1) * σ ^ (n + 1) = Kg n := by
    rw [σp]
    have h : 2 / (n + 1) * (n + 1) = 2 := div_mul_cancel₀ _ N0.ne'
    linear_combination Kg n / 2 * h
  have a0 : 0 < Ag n σ := lt_of_lt_of_le k (A_ge h0 h1 σ0)
  have i1 : IntegrableOn (fun τ : ℝ => Real.exp (-(4 * τ)) * τ ^ (2 * n + 1)) (Ioi 0) :=
    gi_int (by norm_num) (by linarith)
  have i2 : IntegrableOn (fun τ : ℝ => Real.exp (-(4 * τ)) * τ ^ n) (Ioi 0) :=
    gi_int (by norm_num) h0.le
  have j1 : IntegrableOn (fun τ : ℝ => Ag n σ * (2 / (n + 1)) *
      (Real.exp (-(4 * τ)) * τ ^ (2 * n + 1))) (Ioi 0) := Integrable.const_mul i1 _
  have j2 : IntegrableOn (fun τ : ℝ => Ag n σ * Kg n * (Real.exp (-(4 * τ)) * τ ^ n)) (Ioi 0) :=
    Integrable.const_mul i2 _
  have l1 : IntegrableOn (fun τ : ℝ => 2 * pB n τ) (Ioi 0) := Integrable.const_mul (pB_int h0 h1) _
  have l2 := pC_int h0 h1
  have low : ∫ τ in Ioi (0 : ℝ), (Ag n σ * (2 / (n + 1)) *
      (Real.exp (-(4 * τ)) * τ ^ (2 * n + 1)) - Ag n σ * Kg n * (Real.exp (-(4 * τ)) * τ ^ n)) ≤
      ∫ τ in Ioi (0 : ℝ), (2 * pB n τ - pC n τ) := by
    refine setIntegral_mono_on (Integrable.sub j1 j2) (Integrable.sub l1 l2) measurableSet_Ioi
      fun τ hτ => ?_
    have τp : 0 < τ := mem_Ioi.mp hτ
    have τ0 := τp.le
    have r0 := Real.rpow_nonneg τ0 n
    have ep := Real.exp_pos (-(2 * τ))
    have an := A_nonneg (n := n) τ0
    have b := B_low h0 τ0
    have pw : τ ^ (2 * n + 1) = τ ^ n * τ ^ (n + 1) := by
      rw [← Real.rpow_add τp]
      congr 1
      ring
    have key : Ag n σ * (2 / (n + 1) * τ ^ (n + 1) - Kg n) ≤
        Ag n τ * (2 / (n + 1) * τ ^ (n + 1) - Kg n) := by
      have c0 : 0 < 2 / (n + 1) := div_pos two_pos N0
      rcases le_total σ τ with h | h
      · have p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow σ0 h N0.le) c0.le
        exact mul_le_mul_of_nonneg_right (A_mono h0 h1 σ0 h) (by linarith)
      · have p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow τ0 h N0.le) c0.le
        exact mul_le_mul_of_nonpos_right (A_mono h0 h1 τ0 h) (by linarith)
    have w0 : 0 ≤ Real.exp (-(4 * τ)) * τ ^ n := mul_nonneg (Real.exp_pos _).le r0
    have s1 := mul_le_mul_of_nonneg_left key w0
    have v0 : 0 ≤ 2 * (Real.exp (-(2 * τ)) * τ ^ n * Ag n τ) :=
      mul_nonneg two_pos.le (mul_nonneg (mul_nonneg ep.le r0) an)
    have s2 := mul_le_mul_of_nonneg_left b v0
    have e1 : Ag n σ * (2 / (n + 1)) * (Real.exp (-(4 * τ)) * τ ^ (2 * n + 1)) -
        Ag n σ * Kg n * (Real.exp (-(4 * τ)) * τ ^ n) =
        Real.exp (-(4 * τ)) * τ ^ n * (Ag n σ * (2 / (n + 1) * τ ^ (n + 1) - Kg n)) := by
      rw [pw]
      ring
    have e2 : Real.exp (-(4 * τ)) * τ ^ n * (Ag n τ * (2 / (n + 1) * τ ^ (n + 1) - Kg n)) =
        2 * (Real.exp (-(2 * τ)) * τ ^ n * Ag n τ) *
          (Real.exp (-(2 * τ)) * (τ ^ (n + 1) / (n + 1))) -
        Real.exp (-(2 * τ)) * τ ^ n * Ag n τ * (Real.exp (-(2 * τ)) * Kg n) := by
      rw [exp_four]
      ring
    show Ag n σ * (2 / (n + 1)) * (Real.exp (-(4 * τ)) * τ ^ (2 * n + 1)) -
        Ag n σ * Kg n * (Real.exp (-(4 * τ)) * τ ^ n) ≤ 2 * pB n τ - pC n τ
    rw [e1]
    unfold pB pC Cg
    linarith
  have vl : ∫ τ in Ioi (0 : ℝ), (Ag n σ * (2 / (n + 1)) *
      (Real.exp (-(4 * τ)) * τ ^ (2 * n + 1)) - Ag n σ * Kg n * (Real.exp (-(4 * τ)) * τ ^ n)) =
      Ag n σ * (2 / (n + 1)) * Gi 4 (2 * n + 1) - Ag n σ * Kg n * Gi 4 n := by
    rw [integral_sub j1 j2, integral_const_mul, integral_const_mul]
    rfl
  have vr : ∫ τ in Ioi (0 : ℝ), (2 * pB n τ - pC n τ) = 2 * intB n - intC n := by
    rw [integral_sub l1 l2, integral_const_mul]
    rfl
  rw [vl, vr] at low
  have p := mul_lt_mul_of_pos_left hS a0
  linarith

/-- Re u₃ < 0 at n = 2/3, from one inequality between values of G. -/
theorem two_thirds_re_neg (h : Kg (2 / 3) * Gi 4 (2 / 3) < 6 / 5 * Gi 4 (7 / 3)) :
    (uThree (2 / 3)).re < 0 := by
  have c := cross (n := 2 / 3) (by norm_num) (by norm_num) (by
    rw [show (2 : ℝ) / (2 / 3 + 1) = 6 / 5 by norm_num,
      show (2 : ℝ) * (2 / 3) + 1 = 7 / 3 by norm_num]
    exact h)
  rw [uThree_re, show 3 * (Real.pi * (2 / 3) / 2) = Real.pi by ring,
    show Real.pi * (2 / 3) / 2 = Real.pi / 3 by ring, Real.cos_pi, Real.cos_pi_div_three]
  linarith

end FHTNum
