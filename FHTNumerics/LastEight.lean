import FHTNumerics.Seventh
import FHTNumerics.Values

/-!
# The last eight numbers: signs of u₇ at n = 1/7, …, 6/7, and the numbers r at n = 1/3 and 2/3

For the sevenths only the closed form of u₇ and rough bounds for sines are used. For n = 1/3 and 2/3
the number r contains `thirdForm`; a rough bound for D at n = 1/3 and for I₁ at n = 2/3 is enough.
-/

namespace FHTNum
open Set MeasureTheory

/-! ### n = 1/7, …, 6/7 -/

theorem rot_pow (n : ℝ) (k : ℕ) : rot n ^ k =
    (⟨Real.cos (k * (Real.pi * n / 2)), -Real.sin (k * (Real.pi * n / 2))⟩ : ℂ) := by
  rw [← exp_negI, rot, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem rotI_pow (n : ℝ) (k : ℕ) : rotI n ^ k =
    (⟨Real.cos (k * (Real.pi * n / 2)), Real.sin (k * (Real.pi * n / 2))⟩ : ℂ) := by
  rw [rotI_eq, ← map_pow, rot_pow]
  apply Complex.ext <;> simp

theorem rotI_form (n : ℝ) :
    rotI n = (⟨Real.cos (Real.pi * n / 2), Real.sin (Real.pi * n / 2)⟩ : ℂ) := by
  rw [rotI_eq, rot_form]
  apply Complex.ext <;> simp

theorem uSeven_box {n : ℝ} (h0 : 0 < n) (h1 : n < 1) : ∃ A B C H g : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
    0 < H ∧ C ≤ 2 * B ∧ 8 * B ≤ A ∧ 12 * H ≤ A ∧ 5 / 2 * A ≤ g ∧
    (uSeven n).re = Real.cos (3 * (Real.pi * n / 2)) * A + Real.cos (Real.pi * n / 2) * (8 * B) +
      Real.cos (Real.pi * n / 2) * (2 * C + 16 * H) + Real.cos (3 * (Real.pi * n / 2)) * (12 * B) +
      Real.cos (5 * (Real.pi * n / 2)) * (8 * H + 2 * A) + Real.cos (7 * (Real.pi * n / 2)) * g ∧
    (uSeven n).im = Real.sin (3 * (Real.pi * n / 2)) * A + Real.sin (Real.pi * n / 2) * (8 * B) -
      Real.sin (Real.pi * n / 2) * (2 * C + 16 * H) - Real.sin (3 * (Real.pi * n / 2)) * (12 * B) -
      Real.sin (5 * (Real.pi * n / 2)) * (8 * H + 2 * A) - Real.sin (7 * (Real.pi * n / 2)) * g := by
  have k := K_pos h0
  have i := intB_ge h0 h1
  have j : 0 < intB n := by linarith [pow_pos k 3]
  have d := dFive_ge h0 h1
  have q := dFive_sq h0 h1
  have d0 : 0 < dFive n := lt_of_lt_of_le (by positivity) d
  have e := uSeven_eq h0 h1
  rw [rotI_pow, rot_pow, rot_pow, rot_pow, rotI_form, rot_form] at e
  refine ⟨Kg n ^ 2 * dFive n, Kg n ^ 4 * intB n, Kg n ^ 7, Kg n * intB n ^ 2, gSeven n,
    by positivity, by positivity, by positivity, by positivity, ?_, ?_, ?_, gSeven_ge h0 h1, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left i (pow_pos k 4).le
    linarith
  · have := mul_le_mul_of_nonneg_left d (pow_pos k 2).le
    linarith
  · have := mul_le_mul_of_nonneg_left q k.le
    linarith
  · rw [e]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    push_cast
    ring_nf
  · rw [e]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    push_cast
    ring_nf

theorem sin_pos' {x : ℝ} (h0 : 0 < x) (h1 : x < Real.pi) : 0 < Real.sin x :=
  Real.sin_pos_of_pos_of_lt_pi h0 h1

theorem sin_small : Real.sin (Real.pi / 14) ≤ 9 / 40 :=
  (Real.sin_le (by positivity)).trans (by linarith [Real.pi_lt_d2])

theorem half_le_cos {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ Real.pi / 3) : 1 / 2 ≤ Real.cos x := by
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1

/-- Im u₇ < 0 at n = 1/7. -/
theorem seventh1_neg : (uSeven (1 / 7)).im < 0 := by
  obtain ⟨A, B, C, H, g, A0, B0, C0, H0, cb, ba, ha, ga, -, e⟩ :=
    uSeven_box (n := 1 / 7) (by norm_num) (by norm_num)
  have pi := Real.pi_pos
  rw [e, show 7 * (Real.pi * (1 / 7) / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have s1 : 0 < Real.sin (Real.pi * (1 / 7) / 2) := sin_pos' (by linarith) (by linarith)
  have s3 : Real.sin (Real.pi * (1 / 7) / 2) ≤ Real.sin (3 * (Real.pi * (1 / 7) / 2)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have s5 : Real.sin (3 * (Real.pi * (1 / 7) / 2)) ≤ Real.sin (5 * (Real.pi * (1 / 7) / 2)) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have m1 := mul_le_mul_of_nonneg_right s3 B0.le
  have m2 := mul_le_mul_of_nonneg_right s5 A0.le
  have m3 := mul_pos s1 C0
  have m4 := mul_pos s1 H0
  have m5 := mul_pos s1 B0
  have m6 := mul_pos (s1.trans_le (s3.trans s5)) H0
  have m7 := mul_pos (s1.trans_le (s3.trans s5)) A0
  linarith

/-- Re u₇ < 0 at n = 2/7. -/
theorem seventh2_neg : (uSeven (2 / 7)).re < 0 := by
  obtain ⟨A, B, C, H, g, A0, B0, C0, H0, cb, ba, ha, ga, e, -⟩ :=
    uSeven_box (n := 2 / 7) (by norm_num) (by norm_num)
  have pi := Real.pi_pos
  rw [e, show 7 * (Real.pi * (2 / 7) / 2) = Real.pi by ring, Real.cos_pi,
    show 3 * (Real.pi * (2 / 7) / 2) = Real.pi / 2 - Real.pi / 14 by ring, Real.cos_pi_div_two_sub,
    show 5 * (Real.pi * (2 / 7) / 2) = Real.pi - 2 * Real.pi / 7 by ring, Real.cos_pi_sub]
  have c1 := Real.cos_le_one (Real.pi * (2 / 7) / 2)
  have c5 := half_le_cos (x := 2 * Real.pi / 7) (by linarith) (by linarith)
  have m1 := mul_le_mul_of_nonneg_right c1 B0.le
  have m2 := mul_le_mul_of_nonneg_right c1 C0.le
  have m3 := mul_le_mul_of_nonneg_right c1 H0.le
  have m4 := mul_le_mul_of_nonneg_right sin_small A0.le
  have m5 := mul_le_mul_of_nonneg_right sin_small B0.le
  have m6 := mul_le_mul_of_nonneg_right c5 A0.le
  have m7 := mul_le_mul_of_nonneg_right c5 H0.le
  linarith

/-- Im u₇ > 0 at n = 3/7. -/
theorem seventh3_pos : 0 < (uSeven (3 / 7)).im := by
  obtain ⟨A, B, C, H, g, A0, B0, C0, H0, cb, ba, ha, ga, -, e⟩ :=
    uSeven_box (n := 3 / 7) (by norm_num) (by norm_num)
  have pi := Real.pi_pos
  rw [e, show 7 * (Real.pi * (3 / 7) / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_two, show 5 * (Real.pi * (3 / 7) / 2) = Real.pi / 14 + Real.pi by ring,
    Real.sin_add_pi]
  have s1 : 0 < Real.sin (Real.pi * (3 / 7) / 2) := sin_pos' (by linarith) (by linarith)
  have t1 := Real.sin_le_one (Real.pi * (3 / 7) / 2)
  have s3 : 0 < Real.sin (3 * (Real.pi * (3 / 7) / 2)) := sin_pos' (by linarith) (by linarith)
  have t3 := Real.sin_le_one (3 * (Real.pi * (3 / 7) / 2))
  have s5 : 0 < Real.sin (Real.pi / 14) := sin_pos' (by linarith) (by linarith)
  have m1 := mul_le_mul_of_nonneg_left cb s1.le
  have m2 := mul_le_mul_of_nonneg_right t1 H0.le
  have m3 := mul_le_mul_of_nonneg_left ba s3.le
  have m4 := mul_le_mul_of_nonneg_right t3 A0.le
  have m5 := mul_pos s5 H0
  have m6 := mul_pos s5 A0
  have m7 := mul_pos s1 B0
  linarith

/-- Re u₇ > 0 at n = 4/7. -/
theorem seventh4_pos : 0 < (uSeven (4 / 7)).re := by
  obtain ⟨A, B, C, H, g, A0, B0, C0, H0, cb, ba, ha, ga, e, -⟩ :=
    uSeven_box (n := 4 / 7) (by norm_num) (by norm_num)
  have pi := Real.pi_pos
  rw [e, show 7 * (Real.pi * (4 / 7) / 2) = 2 * Real.pi by ring, Real.cos_two_pi,
    show 5 * (Real.pi * (4 / 7) / 2) = Real.pi / 2 - Real.pi / 14 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_two_sub]
  have c1 := half_le_cos (x := Real.pi * (4 / 7) / 2) (by linarith) (by linarith)
  have c3 := Real.neg_one_le_cos (3 * (Real.pi * (4 / 7) / 2))
  have m1 := mul_le_mul_of_nonneg_right c1 B0.le
  have m2 := mul_le_mul_of_nonneg_right c1 C0.le
  have m3 := mul_le_mul_of_nonneg_right c1 H0.le
  have m4 := mul_le_mul_of_nonneg_right sin_small A0.le
  have m5 := mul_le_mul_of_nonneg_right sin_small H0.le
  have m6 := mul_le_mul_of_nonneg_right c3 A0.le
  have m7 := mul_le_mul_of_nonneg_right c3 B0.le
  linarith

/-- Im u₇ < 0 at n = 5/7. -/
theorem seventh5_neg : (uSeven (5 / 7)).im < 0 := by
  obtain ⟨A, B, C, H, g, A0, B0, C0, H0, cb, ba, ha, ga, -, e⟩ :=
    uSeven_box (n := 5 / 7) (by norm_num) (by norm_num)
  have pi := Real.pi_pos
  rw [e, show 7 * (Real.pi * (5 / 7) / 2) = Real.pi / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi,
    Real.sin_pi_div_two, show 3 * (Real.pi * (5 / 7) / 2) = Real.pi / 14 + Real.pi by ring,
    Real.sin_add_pi, show 5 * (Real.pi * (5 / 7) / 2) = -(3 * Real.pi / 14) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_neg,
    show Real.pi * (5 / 7) / 2 = Real.pi / 2 - Real.pi / 7 by ring, Real.sin_pi_div_two_sub]
  have c1 := half_le_cos (x := Real.pi / 7) (by linarith) (by linarith)
  have t1 := Real.cos_le_one (Real.pi / 7)
  have s3 : 0 < Real.sin (Real.pi / 14) := sin_pos' (by linarith) (by linarith)
  have s5 : Real.sin (3 * Real.pi / 14) ≤ 27 / 40 :=
    (Real.sin_le (by positivity)).trans (by linarith [Real.pi_lt_d2])
  have m1 := mul_le_mul_of_nonneg_right t1 B0.le
  have m2 := mul_le_mul_of_nonneg_right c1 C0.le
  have m3 := mul_le_mul_of_nonneg_right c1 H0.le
  have m4 := mul_le_mul_of_nonneg_left ba s3.le
  have m5 := mul_le_mul_of_nonneg_right sin_small A0.le
  have m6 := mul_le_mul_of_nonneg_right s5 A0.le
  have m7 := mul_le_mul_of_nonneg_right s5 H0.le
  have m8 := mul_pos s3 B0
  linarith

/-- Re u₇ < 0 at n = 6/7. -/
theorem seventh6_neg : (uSeven (6 / 7)).re < 0 := by
  obtain ⟨A, B, C, H, g, A0, B0, C0, H0, cb, ba, ha, ga, e, -⟩ :=
    uSeven_box (n := 6 / 7) (by norm_num) (by norm_num)
  have pi := Real.pi_pos
  rw [e, show 7 * (Real.pi * (6 / 7) / 2) = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
    Real.cos_pi, show 3 * (Real.pi * (6 / 7) / 2) = 2 * Real.pi / 7 + Real.pi by ring,
    Real.cos_add_pi, show Real.pi * (6 / 7) / 2 = Real.pi / 2 - Real.pi / 14 by ring,
    Real.cos_pi_div_two_sub]
  have c3 := half_le_cos (x := 2 * Real.pi / 7) (by linarith) (by linarith)
  have c5 := Real.cos_le_one (5 * (Real.pi / 2 - Real.pi / 14))
  have m1 := mul_le_mul_of_nonneg_right sin_small B0.le
  have m2 := mul_le_mul_of_nonneg_right sin_small C0.le
  have m3 := mul_le_mul_of_nonneg_right sin_small H0.le
  have m4 := mul_le_mul_of_nonneg_right c3 A0.le
  have m5 := mul_le_mul_of_nonneg_right c3 B0.le
  have m6 := mul_le_mul_of_nonneg_right c5 A0.le
  have m7 := mul_le_mul_of_nonneg_right c5 H0.le
  linarith

/-! ### n = 1/3 and 2/3 -/

theorem uFive_re {n : ℝ} (h0 : 0 < n) (h1 : n < 1) : (uFive n).re =
    Real.cos (Real.pi * n / 2) * (-4 * Kg n ^ 2 * intB n) +
    Real.cos (Real.pi * n / 2) * (-2 * Kg n ^ 5) +
    Real.cos (3 * (Real.pi * n / 2)) * (-8 * Kg n ^ 2 * intB n) -
    Real.cos (5 * (Real.pi * n / 2)) * dFive n := by
  have e := uFive_eq h0 h1
  rw [rot_pow, rot_pow, rotI_form, rot_form] at e
  rw [e]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  unfold dFive
  push_cast
  ring_nf

theorem uFive_im {n : ℝ} (h0 : 0 < n) (h1 : n < 1) : (uFive n).im =
    Real.sin (Real.pi * n / 2) * (-4 * Kg n ^ 2 * intB n) -
    Real.sin (Real.pi * n / 2) * (-2 * Kg n ^ 5) -
    Real.sin (3 * (Real.pi * n / 2)) * (-8 * Kg n ^ 2 * intB n) +
    Real.sin (5 * (Real.pi * n / 2)) * dFive n := by
  have e := uFive_eq h0 h1
  rw [rot_pow, rot_pow, rotI_form, rot_form] at e
  rw [e]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  unfold dFive
  push_cast
  ring_nf

theorem third1_value : thirdForm (1 / 3) =
    (2 * Kg (1 / 3) ^ 3 + 4 * intB (1 / 3)) ^ 2 - 2 * Kg (1 / 3) * dFive (1 / 3) := by
  have s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold thirdForm
  rw [uOne_re, uOne_im, uThree_re, uThree_im, uFive_re (by norm_num) (by norm_num),
    uFive_im (by norm_num) (by norm_num), intC_eq (by norm_num) (by norm_num),
    show 3 * (Real.pi * (1 / 3) / 2) = Real.pi / 2 by ring,
    show 5 * (Real.pi * (1 / 3) / 2) = Real.pi - Real.pi / 6 by ring,
    show Real.pi * (1 / 3) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_pi_div_six, Real.cos_pi_div_six]
  generalize Kg (1 / 3) = K
  generalize intB (1 / 3) = J
  generalize dFive (1 / 3) = D
  ring_nf
  rw [show Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 by ring,
    show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, s]
  ring

theorem third2_value : thirdForm (2 / 3) =
    (2 * Kg (2 / 3) ^ 3 - 4 * intB (2 / 3)) ^ 2 - 2 * Kg (2 / 3) * dFive (2 / 3) := by
  have s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold thirdForm
  rw [uOne_re, uOne_im, uThree_re, uThree_im, uFive_re (by norm_num) (by norm_num),
    uFive_im (by norm_num) (by norm_num), intC_eq (by norm_num) (by norm_num),
    show 3 * (Real.pi * (2 / 3) / 2) = Real.pi by ring,
    show 5 * (Real.pi * (2 / 3) / 2) = -(Real.pi / 3) + 2 * Real.pi by ring,
    show Real.pi * (2 / 3) / 2 = Real.pi / 3 by ring, Real.sin_pi, Real.cos_pi,
    Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg,
    Real.sin_pi_div_three, Real.cos_pi_div_three]
  generalize Kg (2 / 3) = K
  generalize intB (2 / 3) = J
  generalize dFive (2 / 3) = D
  ring_nf
  rw [show Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 by ring,
    show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, s]
  ring

/-- ∫₀^∞ e^(−2t) t^k dt = k! / 2^(k+1). -/
theorem ex_pow (k : ℕ) : IntegrableOn (fun t : ℝ => ex t * t ^ k) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), ex t * t ^ k = (k.factorial : ℝ) / 2 ^ (k + 1) := by
  have h := gamr k (r := 2) two_pos
  have e : (fun t : ℝ => ex t * t ^ k) = fun t : ℝ => t ^ k * Real.exp (-(2 * t)) := by
    funext t
    exact mul_comm _ _
  rw [e]
  exact h

theorem ex_cubic (c0 c1 c2 c3 : ℝ) :
    IntegrableOn (fun t : ℝ => ex t * (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), ex t * (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) =
      c0 / 2 + c1 / 4 + c2 / 4 + c3 * 3 / 8 := by
  have j (c : ℝ) (k : ℕ) : Integrable (fun t : ℝ => c * (ex t * t ^ k))
      (volume.restrict (Ioi (0 : ℝ))) := Integrable.const_mul (ex_pow k).1 c
  have j01 : Integrable (fun t : ℝ => c0 * (ex t * t ^ 0) + c1 * (ex t * t ^ 1))
      (volume.restrict (Ioi (0 : ℝ))) := (j c0 0).add (j c1 1)
  have j02 : Integrable (fun t : ℝ => c0 * (ex t * t ^ 0) + c1 * (ex t * t ^ 1) +
      c2 * (ex t * t ^ 2)) (volume.restrict (Ioi (0 : ℝ))) := j01.add (j c2 2)
  have j03 : Integrable (fun t : ℝ => c0 * (ex t * t ^ 0) + c1 * (ex t * t ^ 1) +
      c2 * (ex t * t ^ 2) + c3 * (ex t * t ^ 3)) (volume.restrict (Ioi (0 : ℝ))) := j02.add (j c3 3)
  have e : (fun t : ℝ => ex t * (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3)) = fun t : ℝ =>
      c0 * (ex t * t ^ 0) + c1 * (ex t * t ^ 1) + c2 * (ex t * t ^ 2) + c3 * (ex t * t ^ 3) := by
    funext t
    ring
  rw [e]
  refine ⟨j03, ?_⟩
  rw [integral_add j02 (j c3 3), integral_add j01 (j c2 2), integral_add (j c0 0) (j c1 1)]
  simp only [integral_const_mul, (ex_pow _).2, Nat.factorial]
  norm_num
  ring

/-- a ≤ K + p / 2. -/
theorem av_le {n : ℝ} (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) :
    av n t ≤ Kg n + t ^ n / 2 := by
  rw [av_eq h0 h1 ht]
  obtain ⟨i, v⟩ := lin0 (t ^ n) 0 (r := 2) two_pos
  have k := gi_int (c := 2) two_pos h0.le
  have m := setIntegral_mono_on (far_int h0 h1 ht) (Integrable.add k i) measurableSet_Ioi
    fun x hx => by
      have r := Real.rpow_add_le_add_rpow ht (mem_Ioi.mp hx).le h0.le h1.le
      have q := mul_le_mul_of_nonneg_left r (Real.exp_pos (-(2 * x))).le
      show Real.exp (-(2 * x)) * (t + x) ^ n ≤
        Real.exp (-(2 * x)) * x ^ n + (t ^ n + 0 * x) * Real.exp (-(2 * x))
      linarith
  have s : ∫ x in Ioi (0 : ℝ), (Real.exp (-(2 * x)) * x ^ n +
      (t ^ n + 0 * x) * Real.exp (-(2 * x))) = Kg n + (t ^ n / 2 + 0 / 2 ^ 2) := by
    rw [integral_add k i, v]
    rfl
  have m' := m.trans (le_of_eq s)
  unfold Ag
  linarith

theorem third_cube {t : ℝ} (ht : 0 ≤ t) : (t ^ (1 / 3 : ℝ)) ^ 3 = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

/-- ∫₀^t p b ≤ 3/10 t p² at n = 1/3. -/
theorem qq_third {t : ℝ} (ht : 0 ≤ t) :
    qq (1 / 3) t ≤ 3 / 10 * (t * (t ^ (1 / 3 : ℝ)) ^ 2) := by
  have two : ∀ y : ℝ, 0 ≤ y → y ^ (2 / 3 : ℝ) = (y ^ (1 / 3 : ℝ)) ^ 2 := fun y hy => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  have c : Continuous fun y : ℝ => 1 / 2 * y ^ (2 / 3 : ℝ) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have m := intervalIntegral.integral_mono_on ht
    (((p_po (n := 1 / 3) (by norm_num) (by norm_num)).mul
      (b_po (n := 1 / 3) (by norm_num) (by norm_num))).1.intervalIntegrable (μ := volume) 0 t)
    (c.intervalIntegrable 0 t) fun y hy => by
      have b := b_two (n := 1 / 3) (by norm_num) hy.1
      have q := mul_le_mul_of_nonneg_left b (Real.rpow_nonneg hy.1 (1 / 3))
      rw [two y hy.1]
      linarith
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    Real.zero_rpow (by norm_num), Real.rpow_add_one' ht (by norm_num), two t ht] at m
  refine m.trans (le_of_eq ?_)
  ring

/-- D ≤ 9/20 at n = 1/3. -/
theorem dFive_third : dFive (1 / 3) ≤ 9 / 20 := by
  have h0 : (0 : ℝ) < 1 / 3 := by norm_num
  have h1 : (1 / 3 : ℝ) < 1 := by norm_num
  have k : Kg (1 / 3) ≤ 9 / 25 := by
    rw [Kg_eq]
    exact value_two_third.2.trans (by norm_num)
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have q := qq_po h0 h1
  have g : Po fun t => 8 * (t ^ (1 / 3 : ℝ) * av (1 / 3) t * Bg (1 / 3) t * qq (1 / 3) t) +
      2 * (t ^ (1 / 3 : ℝ) * av (1 / 3) t ^ 2 * Bg (1 / 3) t ^ 2) := by po
  obtain ⟨i, v⟩ := ex_cubic 0 (81 / 1250 + 3 / 25 + 1 / 24) (3 / 50 + 1 / 12 + 36 / 125 + 1 / 5)
    (18 / 125 + 2 / 5)
  have m := setIntegral_mono_on g.integrable i measurableSet_Ioi fun t ht => by
    have t0 : 0 ≤ t := (mem_Ioi.mp ht).le
    have a1 := av_le h0 h1 t0
    have a0 := (K_nonneg (1 / 3)).trans (av_ge h0 h1 t0)
    have b1 := b_two h0 t0
    have b0 := B_nonneg h0 t0
    have q1 := qq_third t0
    have q0 : 0 ≤ qq (1 / 3) t := by
      have := qq_ge h0 h1 t0
      nlinarith [sq_nonneg (Bg (1 / 3) t)]
    have c := third_cube t0
    have p0 := Real.rpow_nonneg t0 (1 / 3 : ℝ)
    refine mul_le_mul_of_nonneg_left ?_ (ex_pos t).le
    generalize t ^ (1 / 3 : ℝ) = y at *
    have a2 : av (1 / 3) t ≤ 9 / 25 + y / 2 := by linarith
    have l1 : y ≤ (2 + t) / 3 := by
      rw [← c]
      nlinarith [mul_nonneg (sq_nonneg (y - 1)) (by linarith : 0 ≤ y + 2)]
    have l2 : y ^ 2 ≤ (1 + 2 * t) / 3 := by
      rw [← c]
      nlinarith [mul_nonneg (sq_nonneg (y - 1)) (by linarith : 0 ≤ 2 * y + 1)]
    have r1 : y * av (1 / 3) t * Bg (1 / 3) t * qq (1 / 3) t ≤
        y * (9 / 25 + y / 2) * (y / 2) * (3 / 10 * (t * y ^ 2)) := by gcongr
    have r2 : y * av (1 / 3) t ^ 2 * Bg (1 / 3) t ^ 2 ≤ y * (9 / 25 + y / 2) ^ 2 * (y / 2) ^ 2 := by
      gcongr
    have e1 : y * (9 / 25 + y / 2) * (y / 2) * (3 / 10 * (t * y ^ 2)) =
        3 / 20 * t ^ 2 * (9 / 25 * y + y ^ 2 / 2) := by
      linear_combination (3 / 20 * t * (9 / 25 * y + y ^ 2 / 2)) * c
    have e2 : y * (9 / 25 + y / 2) ^ 2 * (y / 2) ^ 2 =
        1 / 4 * t * (81 / 625 + 9 / 25 * y + y ^ 2 / 4) := by
      linear_combination (1 / 4 * (81 / 625 + 9 / 25 * y + y ^ 2 / 4)) * c
    have t2 : 0 ≤ t ^ 2 := sq_nonneg t
    have f1 := mul_le_mul_of_nonneg_left l1 t2
    have f2 := mul_le_mul_of_nonneg_left l2 t2
    have f3 := mul_le_mul_of_nonneg_left l1 t0
    have f4 := mul_le_mul_of_nonneg_left l2 t0
    linarith
  rw [v, ← d_int h0 h1] at m
  linarith

/-- I₁ ≤ 5/4. -/
theorem intB_le {n : ℝ} (h0 : 0 < n) (h1 : n < 1) : intB n ≤ 5 / 4 := by
  obtain ⟨i, v⟩ := ex_cubic (1 / 2) (3 / 2) (3 / 2) (1 / 2)
  have m := setIntegral_mono_on (pab_po h0 h1).integrable i measurableSet_Ioi fun t ht => by
    have t0 : 0 ≤ t := (mem_Ioi.mp ht).le
    have p1 := rpow_le h0 h1 t0
    have p0 := Real.rpow_nonneg t0 n
    have a1 := A_le h0 h1 t0
    have a0 := A_nonneg (n := n) t0
    rw [← av_eq h0 h1 t0] at a1 a0
    have b1 := b_two h0 t0
    have b0 := B_nonneg h0 t0
    refine mul_le_mul_of_nonneg_left ?_ (ex_pos t).le
    have b2 : Bg n t ≤ (1 + t) / 2 := by linarith
    have r : t ^ n * av n t * Bg n t ≤ (1 + t) * (1 + t) * ((1 + t) / 2) := by gcongr
    unfold pab
    linarith
  rw [v, ← intB_eq h0 h1] at m
  linarith

/-- r > 0 at n = 1/3, eighth powers. -/
theorem third1_pos : 0 < rSevenThird1 := by
  have h0 : (0 : ℝ) < 1 / 3 := by norm_num
  have h1 : (1 / 3 : ℝ) < 1 := by norm_num
  have k1 : Kg (1 / 3) ≤ 9 / 25 := by
    rw [Kg_eq]
    exact value_two_third.2.trans (by norm_num)
  have k2 : 7 / 20 ≤ Kg (1 / 3) := by
    rw [Kg_eq]
    exact le_trans (by norm_num) value_two_third.1
  have i := intB_ge h0 h1
  have d := dFive_third
  have e := third1_value
  have m : (uThree (1 / 3)).im = -(4 * intB (1 / 3) + Kg (1 / 3) ^ 3) := by
    rw [uThree_im, intC_eq h0 h1, show 3 * (Real.pi * (1 / 3) / 2) = Real.pi / 2 by ring,
      show Real.pi * (1 / 3) / 2 = Real.pi / 6 by ring, Real.sin_pi_div_two, Real.sin_pi_div_six]
    ring
  have c : (7 / 20 : ℝ) ^ 3 ≤ Kg (1 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) k2 3
  have kd : Kg (1 / 3) * dFive (1 / 3) ≤ 9 / 25 * (9 / 20) :=
    mul_le_mul k1 d (le_trans (by positivity) (le_trans
      (mul_nonneg (by positivity) (intB_nonneg h0)) (dFive_ge h0 h1))) (by norm_num)
  have s := sq_nonneg (2 * Kg (1 / 3) ^ 3 + 4 * intB (1 / 3))
  unfold rSevenThird1
  rw [e, m]
  norm_num at c ⊢
  linarith

/-- r > 0 at n = 2/3, eighth powers. -/
theorem third2_pos : 0 < rSevenThird2 := by
  have h0 : (0 : ℝ) < 2 / 3 := by norm_num
  have h1 : (2 / 3 : ℝ) < 1 := by norm_num
  have k := K_pos h0
  have i := intB_ge h0 h1
  have j := intB_le h0 h1
  have e := third2_value
  have m : (uThree (2 / 3)).re = Kg (2 / 3) ^ 3 - 4 * intB (2 / 3) := by
    rw [uThree_re, intC_eq h0 h1, show 3 * (Real.pi * (2 / 3) / 2) = Real.pi by ring,
      show Real.pi * (2 / 3) / 2 = Real.pi / 3 by ring, Real.cos_pi, Real.cos_pi_div_three]
    ring
  have k3 := pow_pos k 3
  have d := dFive_ge h0 h1
  have kd : 0 ≤ Kg (2 / 3) * dFive (2 / 3) :=
    mul_nonneg k.le (le_trans (mul_nonneg (by positivity) (intB_nonneg h0)) d)
  have s : (2 * Kg (2 / 3) ^ 3 - 4 * intB (2 / 3)) ^ 2 ≤
      5 * (4 * intB (2 / 3) - Kg (2 / 3) ^ 3) := by
    nlinarith
  unfold rSevenThird2
  rw [e, m]
  linarith

end FHTNum
