import FHTNumerics.Chain

/-!
# u₅ in closed form, up to one number with a known bound

For 0 < n < 1, with ρ = e^(−iπn/2), K = K₀ and I₁ = `intB n`,

  u₅ = −4 K² I₁ ρ⁻¹ − 2 K⁵ ρ − 8 K² I₁ ρ³ + d ρ⁵,  d ≤ −8 K² I₁,  2 I₁ ≥ K³   (`uFive_form`).

All the nested integrals but one can be done in closed form. With a = A, b = B, p = τ^n the reason is
a' = 2a − p and b' = p − 2b: every integrand below is e^(−2τ) times a polynomial in functions of
this kind, and `ftc` integrates it. No numerical value is needed for the signs of u₅.
-/

namespace FHTNum
open Set MeasureTheory Filter Topology

/-! ### Functions of polynomial growth -/

/-- e^(−2t). -/
noncomputable def ex (t : ℝ) : ℝ := Real.exp (-(2 * t))

theorem ex_pos (t : ℝ) : 0 < ex t := Real.exp_pos _

theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem ex_le {t : ℝ} (ht : 0 ≤ t) : ex t ≤ 1 := Real.exp_le_one_iff.2 (by linarith)

theorem ex_mul_exp (t : ℝ) : ex t * Real.exp (2 * t) = 1 := by
  rw [ex, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem ex_add (s t : ℝ) : ex (s + t) = ex s * ex t := by
  rw [ex, ex, ex, ← Real.exp_add]
  congr 1
  ring

theorem ex_deriv (t : ℝ) : HasDerivAt ex (-2 * ex t) t := by
  have h : HasDerivAt (fun s : ℝ => -(2 * s)) (-2) t := by
    have h' := ((hasDerivAt_id t).const_mul (2 : ℝ)).neg
    rw [mul_one] at h'
    exact h'
  exact h.exp.congr_deriv (by rw [ex]; ring)

theorem ex_cont : Continuous ex := by
  unfold ex
  fun_prop

/-- Continuous, and at most polynomially large on [0, ∞). -/
def Po (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ t, 0 ≤ t → |f t| ≤ c * (1 + t) ^ k

theorem Po.mul {f g : ℝ → ℝ} (hf : Po f) (hg : Po g) : Po fun t => f t * g t := by
  obtain ⟨cf, c, k, c0, h⟩ := hf
  obtain ⟨cg, d, l, d0, h'⟩ := hg
  refine ⟨cf.mul cg, c * d, k + l, mul_nonneg c0 d0, fun t ht => ?_⟩
  rw [abs_mul]
  calc |f t| * |g t| ≤ (c * (1 + t) ^ k) * (d * (1 + t) ^ l) :=
        mul_le_mul (h t ht) (h' t ht) (abs_nonneg _) (by positivity)
    _ = c * d * (1 + t) ^ (k + l) := by ring

theorem Po.add {f g : ℝ → ℝ} (hf : Po f) (hg : Po g) : Po fun t => f t + g t := by
  obtain ⟨cf, c, k, c0, h⟩ := hf
  obtain ⟨cg, d, l, d0, h'⟩ := hg
  refine ⟨cf.add cg, c + d, k + l, add_nonneg c0 d0, fun t ht => ?_⟩
  have o : (1 : ℝ) ≤ 1 + t := by linarith
  have p1 : (1 + t) ^ k ≤ (1 + t) ^ (k + l) := pow_le_pow_right₀ o (Nat.le_add_right k l)
  have p2 : (1 + t) ^ l ≤ (1 + t) ^ (k + l) := pow_le_pow_right₀ o (Nat.le_add_left l k)
  have m1 := mul_le_mul_of_nonneg_left p1 c0
  have m2 := mul_le_mul_of_nonneg_left p2 d0
  have a := abs_add_le (f t) (g t)
  linarith [h t ht, h' t ht]

theorem Po.const (c : ℝ) : Po fun _ => c :=
  ⟨continuous_const, |c|, 0, abs_nonneg c, fun t _ => by simp⟩

theorem Po.smul {f : ℝ → ℝ} (c : ℝ) (hf : Po f) : Po fun t => c * f t := (Po.const c).mul hf

theorem Po.sub {f g : ℝ → ℝ} (hf : Po f) (hg : Po g) : Po fun t => f t - g t := by
  have h := hf.add (hg.smul (-1))
  have e : (fun t => f t + -1 * g t) = fun t => f t - g t := by
    funext t
    ring
  rwa [e] at h

theorem Po.expo : Po ex :=
  ⟨ex_cont, 1, 0, zero_le_one, fun t ht => by
    rw [abs_of_pos (ex_pos t)]
    simpa using ex_le ht⟩

/-- e^(−2t) f(t) is integrable. -/
theorem Po.integrable {f : ℝ → ℝ} (hf : Po f) : IntegrableOn (fun t => ex t * f t) (Ioi 0) := by
  obtain ⟨cf, c, k, c0, h⟩ := hf
  have g : IntegrableOn (fun t : ℝ => (1 + t) ^ k * Real.exp (-(2 * t))) (Ioi 0) := by
    have e : (fun t : ℝ => (1 + t) ^ k * Real.exp (-(2 * t))) = fun t : ℝ =>
        ∑ m ∈ Finset.range (k + 1), (k.choose m : ℝ) * (t ^ m * Real.exp (-(2 * t))) := by
      funext t
      rw [add_comm, add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [one_pow]
      ring
    rw [e]
    exact integrable_finsetSum _ fun m _ => Integrable.const_mul (gamr m two_pos).1 _
  refine Integrable.mono' (Integrable.const_mul g c) (ex_cont.mul cf).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
  have b := mul_le_mul_of_nonneg_left (h t (mem_Ioi.mp ht).le) (ex_pos t).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ex_pos t)]
  refine b.trans (le_of_eq ?_)
  rw [ex]
  ring

/-- e^(−2t) f(t) tends to 0. -/
theorem Po.tendsto {f : ℝ → ℝ} (hf : Po f) : Tendsto (fun t => ex t * f t) atTop (𝓝 0) := by
  obtain ⟨cf, c, k, c0, h⟩ := hf
  have l : Tendsto (fun t : ℝ => c * Real.exp 1 * ((1 + t) ^ k * Real.exp (-(1 + t)))) atTop
      (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    simpa using h1.const_mul (c * Real.exp 1)
  refine squeeze_zero_norm' ?_ l
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have e : ex t ≤ Real.exp 1 * Real.exp (-(1 + t)) := by
    rw [ex, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have q : 0 ≤ c * (1 + t) ^ k := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ex_pos t)]
  calc ex t * |f t| ≤ ex t * (c * (1 + t) ^ k) := mul_le_mul_of_nonneg_left (h t ht) (ex_pos t).le
    _ ≤ Real.exp 1 * Real.exp (-(1 + t)) * (c * (1 + t) ^ k) := mul_le_mul_of_nonneg_right e q
    _ = _ := by ring

theorem prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun s => ∫ y in (0 : ℝ)..s, f y) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

theorem prim_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous fun s => ∫ y in (0 : ℝ)..s, f y :=
  continuous_iff_continuousAt.2 fun t => (prim_deriv hf t).continuousAt

/-- e^(−2t) ∫₀^t e^(2y) f(y) dy. -/
theorem Po.lag {f : ℝ → ℝ} (hf : Po f) :
    Po fun t => ex t * ∫ y in (0 : ℝ)..t, Real.exp (2 * y) * f y := by
  obtain ⟨cf, c, k, c0, h⟩ := hf
  have ce : Continuous fun y : ℝ => Real.exp (2 * y) * f y := Continuous.mul (by fun_prop) cf
  refine ⟨ex_cont.mul (prim_cont ce), c, k + 1, c0, fun t ht => ?_⟩
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := fun y : ℝ => Real.exp (2 * y) * f y) (C := Real.exp (2 * t) * (c * (1 + t) ^ k)) (by
      intro y hy
      rw [uIoc_of_le ht] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have s : (1 + y) ^ k ≤ (1 + t) ^ k :=
        pow_le_pow_left₀ (by linarith [hy.1]) (by linarith [hy.2]) k
      exact mul_le_mul (Real.exp_le_exp.2 (by linarith [hy.2]))
        ((h y hy.1.le).trans (mul_le_mul_of_nonneg_left s c0)) (abs_nonneg _) (Real.exp_pos _).le)
  rw [sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at b
  rw [abs_mul, abs_of_pos (ex_pos t)]
  have q : 0 ≤ c * (1 + t) ^ k := by positivity
  calc ex t * |∫ y in (0 : ℝ)..t, Real.exp (2 * y) * f y|
      ≤ ex t * (Real.exp (2 * t) * (c * (1 + t) ^ k) * t) :=
        mul_le_mul_of_nonneg_left b (ex_pos t).le
    _ = ex t * Real.exp (2 * t) * (c * (1 + t) ^ k * t) := by ring
    _ = c * (1 + t) ^ k * t := by rw [ex_mul_exp, one_mul]
    _ ≤ c * (1 + t) ^ k * (1 + t) := mul_le_mul_of_nonneg_left (by linarith) q
    _ = c * (1 + t) ^ (k + 1) := by ring

/-- ∫₀^t f. -/
theorem Po.prim {f : ℝ → ℝ} (hf : Po f) : Po fun t => ∫ y in (0 : ℝ)..t, f y := by
  obtain ⟨cf, c, k, c0, h⟩ := hf
  refine ⟨prim_cont cf, c, k + 1, c0, fun t ht => ?_⟩
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := f) (C := c * (1 + t) ^ k) (by
      intro y hy
      rw [uIoc_of_le ht] at hy
      exact (h y hy.1.le).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith [hy.1]) (by linarith [hy.2]) k) c0))
  rw [sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at b
  have q : 0 ≤ c * (1 + t) ^ k := by positivity
  calc _ ≤ c * (1 + t) ^ k * t := b
    _ ≤ c * (1 + t) ^ k * (1 + t) := mul_le_mul_of_nonneg_left (by linarith) q
    _ = c * (1 + t) ^ (k + 1) := by ring

/-- ∫₀^∞ (e^(−2t) f(t))' dt = −f(0). -/
theorem ftc {f d g : ℝ → ℝ} (hf : Po f) (hg : Po g) (hd : ∀ t, HasDerivAt f (d t) t)
    (e : ∀ t, d t - 2 * f t = g t) : ∫ t in Ioi (0 : ℝ), ex t * g t = -f 0 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ)) (m := 0)
    (f := fun t => ex t * f t) (f' := fun t => ex t * g t)
    (ex_cont.mul hf.1).continuousWithinAt
    (fun t _ => ((ex_deriv t).mul (hd t)).congr_deriv (by rw [← e t]; ring)) hg.integrable hf.tendsto
  rw [h, ex_zero]
  ring

/-- ∫₀^∞ e^(−2y) f(t+y) dy = e^(2t) (∫₀^∞ − ∫₀^t) e^(−2y) f(y) dy. -/
theorem tail_eq {f : ℝ → ℝ} (hf : Po f) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in Ioi (0 : ℝ), ex y * f (t + y) =
      Real.exp (2 * t) * ((∫ y in Ioi (0 : ℝ), ex y * f y) - ∫ y in (0 : ℝ)..t, ex y * f y) := by
  have s : ∫ y in Ioi (0 : ℝ), ex (t + y) * f (t + y) = ∫ y in Ioi t, ex y * f y := by
    have h := (measurePreserving_add_left (volume : Measure ℝ) t).setIntegral_preimage_emb
      (measurableEmbedding_addLeft t) (fun y => ex y * f y) (Ioi t)
    simpa using h
  have j := intervalIntegral.integral_interval_add_Ioi hf.integrable
    (hf.integrable.mono_set (Ioi_subset_Ioi ht))
  rw [← j, add_sub_cancel_left, ← s, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show ex y * f (t + y) = Real.exp (2 * t) * (ex (t + y) * f (t + y))
  rw [ex_add]
  linear_combination (-(ex y * f (t + y))) * ex_mul_exp t

theorem tail_int {f : ℝ → ℝ} (hf : Po f) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun y => ex y * f (t + y)) (Ioi 0) := by
  obtain ⟨cf, c, k, c0, h⟩ := hf
  refine Po.integrable (f := fun y => f (t + y))
    ⟨cf.comp (continuous_const.add continuous_id), c * (1 + t) ^ k, k, by positivity, fun y hy => ?_⟩
  refine (h (t + y) (by linarith)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by nlinarith) k) c0

/-- The tail of e^(−2t) f(t), times e^(2t), grows polynomially. -/
theorem Po.tail {f : ℝ → ℝ} (hf : Po f) :
    Po fun t => Real.exp (2 * t) *
      ((∫ y in Ioi (0 : ℝ), ex y * f y) - ∫ y in (0 : ℝ)..t, ex y * f y) := by
  have hf' := hf
  obtain ⟨cf, c, k, c0, h⟩ := hf
  have q : Po fun y => (1 + y) ^ k :=
    ⟨by fun_prop, 1, k, zero_le_one, fun y hy => by
      rw [abs_of_nonneg (by positivity), one_mul]⟩
  have q0 : 0 ≤ ∫ y in Ioi (0 : ℝ), ex y * (1 + y) ^ k :=
    setIntegral_nonneg measurableSet_Ioi fun y hy =>
      mul_nonneg (ex_pos y).le (pow_nonneg (by linarith [mem_Ioi.mp hy]) k)
  refine ⟨Continuous.mul (by fun_prop) (continuous_const.sub (prim_cont (ex_cont.mul cf))),
    c * ∫ y in Ioi (0 : ℝ), ex y * (1 + y) ^ k, k, mul_nonneg c0 q0, fun t ht => ?_⟩
  beta_reduce
  rw [← tail_eq hf' ht, ← Real.norm_eq_abs]
  have b := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun y => ex y * f (t + y))
    (Integrable.const_mul q.integrable (c * (1 + t) ^ k))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => by
      have y0 : 0 < y := mem_Ioi.mp hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (ex_pos y)]
      have m : (1 + (t + y)) ^ k ≤ (1 + t) ^ k * (1 + y) ^ k := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith) (by nlinarith) k
      calc ex y * |f (t + y)| ≤ ex y * (c * ((1 + t) ^ k * (1 + y) ^ k)) :=
            mul_le_mul_of_nonneg_left ((h (t + y) (by linarith)).trans
              (mul_le_mul_of_nonneg_left m c0)) (ex_pos y).le
        _ = c * (1 + t) ^ k * (ex y * (1 + y) ^ k) := by ring)
  refine b.trans (le_of_eq ?_)
  rw [integral_const_mul]
  ring

/-! ### The functions a, b, p -/

section
variable {n : ℝ}

theorem p_po (h0 : 0 < n) (h1 : n < 1) : Po fun t : ℝ => t ^ n :=
  ⟨Real.continuous_rpow_const h0.le, 1, 1, zero_le_one, fun t ht => by
    rw [abs_of_nonneg (Real.rpow_nonneg ht n), one_mul, pow_one]
    exact rpow_le h0 h1 ht⟩

/-- A, continued to the whole line by its closed formula. -/
noncomputable def av (n t : ℝ) : ℝ :=
  Real.exp (2 * t) * ((∫ y in Ioi (0 : ℝ), ex y * y ^ n) - ∫ y in (0 : ℝ)..t, ex y * y ^ n)

theorem av_eq (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) : av n t = Ag n t :=
  (tail_eq (p_po h0 h1) ht).symm

theorem av_zero : av n 0 = Kg n := by
  unfold av
  rw [intervalIntegral.integral_same, mul_zero, Real.exp_zero, one_mul, sub_zero]
  rfl

theorem av_po (h0 : 0 < n) (h1 : n < 1) : Po (av n) := (p_po h0 h1).tail

theorem exp_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (2 * s)) (2 * Real.exp (2 * t)) t := by
  have h : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  exact h.exp.congr_deriv (by ring)

/-- (e^(2t) (c − ∫₀^t e^(−2y) f))' = 2 (…) − f. -/
theorem lead_deriv {f : ℝ → ℝ} (hf : Continuous f) (c t : ℝ) :
    HasDerivAt (fun s => Real.exp (2 * s) * (c - ∫ y in (0 : ℝ)..s, ex y * f y))
      (2 * (Real.exp (2 * t) * (c - ∫ y in (0 : ℝ)..t, ex y * f y)) - f t) t := by
  have h := (exp_deriv t).mul ((prim_deriv (ex_cont.mul hf) t).const_sub c)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  linear_combination (-(f t)) * ex_mul_exp t

/-- (e^(−2t) ∫₀^t e^(2y) f)' = f − 2 (…). -/
theorem lag_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun s => ex s * ∫ y in (0 : ℝ)..s, Real.exp (2 * y) * f y)
      (f t - 2 * (ex t * ∫ y in (0 : ℝ)..t, Real.exp (2 * y) * f y)) t := by
  have ce : Continuous fun y : ℝ => Real.exp (2 * y) * f y := Continuous.mul (by fun_prop) hf
  have h := (ex_deriv t).mul (prim_deriv ce t)
  refine h.congr_deriv ?_
  linear_combination (f t) * ex_mul_exp t

theorem av_deriv (h0 : 0 < n) (t : ℝ) : HasDerivAt (av n) (2 * av n t - t ^ n) t :=
  lead_deriv (Real.continuous_rpow_const h0.le) _ t

theorem b_po (h0 : 0 < n) (h1 : n < 1) : Po (Bg n) := (p_po h0 h1).lag

theorem b_deriv (h0 : 0 < n) (t : ℝ) : HasDerivAt (Bg n) (t ^ n - 2 * Bg n t) t :=
  lag_deriv (Real.continuous_rpow_const h0.le) t

theorem b_zero : Bg n 0 = 0 := by
  unfold Bg
  rw [intervalIntegral.integral_same, mul_zero]

theorem av_ge (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) : Kg n ≤ av n t := by
  rw [av_eq h0 h1 ht]
  exact A_ge h0 h1 ht

/-- 2 A(t) ≥ t^n. -/
theorem av_two (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) : t ^ n ≤ 2 * av n t := by
  rw [av_eq h0 h1 ht]
  obtain ⟨i, v⟩ := lin0 (t ^ n) 0 (r := 2) two_pos
  have m := setIntegral_mono_on i (far_int h0 h1 ht) measurableSet_Ioi fun x hx => by
    have x0 : 0 < x := mem_Ioi.mp hx
    have r := Real.rpow_le_rpow ht (by linarith : t ≤ t + x) h0.le
    have q := mul_le_mul_of_nonneg_left r (Real.exp_pos (-(2 * x))).le
    show (t ^ n + 0 * x) * Real.exp (-(2 * x)) ≤ Real.exp (-(2 * x)) * (t + x) ^ n
    linarith
  rw [v] at m
  unfold Ag
  linarith

/-- p a b. -/
noncomputable def pab (n t : ℝ) : ℝ := t ^ n * av n t * Bg n t

theorem pab_po (h0 : 0 < n) (h1 : n < 1) : Po (pab n) :=
  ((p_po h0 h1).mul (av_po h0 h1)).mul (b_po h0 h1)

/-- e^(2t) ∫_t^∞ e^(−2y) p a b. -/
noncomputable def lead (n t : ℝ) : ℝ :=
  Real.exp (2 * t) * ((∫ y in Ioi (0 : ℝ), ex y * pab n y) - ∫ y in (0 : ℝ)..t, ex y * pab n y)

/-- e^(−2t) ∫₀^t e^(2y) p a b. -/
noncomputable def lagg (n t : ℝ) : ℝ := ex t * ∫ y in (0 : ℝ)..t, Real.exp (2 * y) * pab n y

/-- ∫₀^t p a. -/
noncomputable def mid (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, y ^ n * av n y

theorem intB_eq (h0 : 0 < n) (h1 : n < 1) : intB n = ∫ t in Ioi (0 : ℝ), ex t * pab n t := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  show Real.exp (-(2 * t)) * t ^ n * Ag n t * Bg n t = ex t * (t ^ n * av n t * Bg n t)
  rw [av_eq h0 h1 (mem_Ioi.mp ht).le, ex]
  ring

theorem lead_zero (h0 : 0 < n) (h1 : n < 1) : lead n 0 = intB n := by
  unfold lead
  rw [intervalIntegral.integral_same, mul_zero, Real.exp_zero, one_mul, sub_zero, intB_eq h0 h1]

/-! ### The integrals -/

/-- ∫ e^(−4t) p a = K² / 2. -/
theorem int_pa (h0 : 0 < n) (h1 : n < 1) :
    ∫ t in Ioi (0 : ℝ), ex t * (ex t * (t ^ n * av n t)) = Kg n ^ 2 / 2 := by
  have a := av_po h0 h1
  have h := ftc (f := fun t => -(1 / 2) * (ex t * (av n t * av n t)))
    (g := fun t => ex t * (t ^ n * av n t)) ((Po.expo.mul (a.mul a)).smul _)
    (Po.expo.mul ((p_po h0 h1).mul a))
    (fun t => ((ex_deriv t).mul ((av_deriv h0 t).mul (av_deriv h0 t))).const_mul _)
    (fun t => by simp only [Pi.mul_apply]; ring)
  rw [h]
  simp only [ex_zero, av_zero]
  ring

/-- I₂ = K³ / 2. -/
theorem intC_eq (h0 : 0 < n) (h1 : n < 1) : intC n = Kg n ^ 3 / 2 := by
  have e : intC n = ∫ t in Ioi (0 : ℝ), Kg n * (ex t * (ex t * (t ^ n * av n t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    show Real.exp (-(2 * t)) * t ^ n * Ag n t * (Real.exp (-(2 * t)) * Kg n) =
      Kg n * (ex t * (ex t * (t ^ n * av n t)))
    rw [av_eq h0 h1 (mem_Ioi.mp ht).le, ex]
    ring
  rw [e, integral_const_mul, int_pa h0 h1]
  ring

/-- 2 I₁ ≥ K³. -/
theorem intB_ge (h0 : 0 < n) (h1 : n < 1) : Kg n ^ 3 ≤ 2 * intB n := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have p := p_po h0 h1
  have q1 := (pab_po h0 h1).smul 2
  have q2 := (p.mul (a.mul a))
  have h := ftc (f := fun t => -1 * (av n t * av n t * Bg n t))
    (g := fun t => 2 * pab n t - t ^ n * (av n t * av n t)) (((a.mul a).mul b).smul _)
    (q1.sub q2)
    (fun t => (((av_deriv h0 t).mul (av_deriv h0 t)).mul (b_deriv h0 t)).const_mul _)
    (fun t => by simp only [Pi.mul_apply, pab]; ring)
  have k0 := K_pos h0
  have m : ∫ t in Ioi (0 : ℝ), Kg n ^ 2 * (ex t * t ^ n) ≤
      ∫ t in Ioi (0 : ℝ), (2 * (ex t * pab n t) -
        ex t * (2 * pab n t - t ^ n * (av n t * av n t))) := by
    refine setIntegral_mono_on (Integrable.const_mul p.integrable _)
      (Integrable.sub (Integrable.const_mul (pab_po h0 h1).integrable _) (q1.sub q2).integrable)
      measurableSet_Ioi fun t ht => ?_
    have t0 := (mem_Ioi.mp ht).le
    have g := av_ge h0 h1 t0
    have s : Kg n ^ 2 ≤ av n t * av n t := by nlinarith
    have w : 0 ≤ ex t * t ^ n := mul_nonneg (ex_pos t).le (Real.rpow_nonneg t0 n)
    have := mul_le_mul_of_nonneg_left s w
    linarith
  rw [integral_sub (Integrable.const_mul (pab_po h0 h1).integrable _) (q1.sub q2).integrable,
    integral_const_mul, integral_const_mul, h, ← intB_eq h0 h1] at m
  simp only [b_zero] at m
  have k : ∫ t in Ioi (0 : ℝ), ex t * t ^ n = Kg n := rfl
  rw [k] at m
  linarith

theorem mid_po (h0 : 0 < n) (h1 : n < 1) : Po (mid n) := ((p_po h0 h1).mul (av_po h0 h1)).prim

theorem mid_deriv (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : HasDerivAt (mid n) (t ^ n * av n t) t :=
  prim_deriv ((p_po h0 h1).mul (av_po h0 h1)).1 t

theorem lead_po (h0 : 0 < n) (h1 : n < 1) : Po (lead n) := (pab_po h0 h1).tail

theorem lead_der (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    HasDerivAt (lead n) (2 * lead n t - pab n t) t := lead_deriv (pab_po h0 h1).1 _ t

theorem lagg_po (h0 : 0 < n) (h1 : n < 1) : Po (lagg n) := (pab_po h0 h1).lag

theorem lagg_der (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    HasDerivAt (lagg n) (pab n t - 2 * lagg n t) t := lag_deriv (pab_po h0 h1).1 t

/-- The coefficient of ρ³, divided by K. -/
noncomputable def cTwo (n t : ℝ) : ℝ :=
  t ^ n * (-8 * (ex t * (av n t * mid n t)) + 4 * (ex t * (av n t * av n t * Bg n t)) +
    -8 * (ex t * lead n t))

theorem cTwo_po (h0 : 0 < n) (h1 : n < 1) : Po (cTwo n) := by
  have a := av_po h0 h1
  exact (p_po h0 h1).mul ((((Po.expo.mul (a.mul (mid_po h0 h1))).smul _).add
    ((Po.expo.mul ((a.mul a).mul (b_po h0 h1))).smul _)).add ((Po.expo.mul (lead_po h0 h1)).smul _))

theorem int_two (h0 : 0 < n) (h1 : n < 1) :
    ∫ t in Ioi (0 : ℝ), ex t * cTwo n t = -8 * Kg n * intB n := by
  have a := av_po h0 h1
  have da := av_deriv (n := n) h0
  have h := ftc (g := cTwo n)
    (f := fun t => 4 * (ex t * (av n t * av n t * mid n t)) + 8 * (ex t * (av n t * lead n t)) +
      -4 * (ex t * (av n t * av n t * av n t * Bg n t)))
    ((((Po.expo.mul ((a.mul a).mul (mid_po h0 h1))).smul _).add
      ((Po.expo.mul (a.mul (lead_po h0 h1))).smul _)).add
      ((Po.expo.mul (((a.mul a).mul a).mul (b_po h0 h1))).smul _)) (cTwo_po h0 h1)
    (fun t => ((((ex_deriv t).mul (((da t).mul (da t)).mul (mid_deriv h0 h1 t))).const_mul _).add
      (((ex_deriv t).mul ((da t).mul (lead_der h0 h1 t))).const_mul _)).add
      (((ex_deriv t).mul ((((da t).mul (da t)).mul (da t)).mul (b_deriv h0 t))).const_mul _))
    (fun t => by simp only [Pi.mul_apply, cTwo, pab]; ring)
  rw [h]
  simp only [ex_zero, av_zero, b_zero, lead_zero h0 h1,
    show mid n 0 = 0 from intervalIntegral.integral_same]
  ring

/-- 2 P ≥ a² b + a³, where P = `lead`. -/
theorem lead_ge (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) :
    av n t * av n t * Bg n t + av n t * av n t * av n t ≤ 2 * lead n t := by
  have a := av_po h0 h1
  have da := av_deriv (n := n) h0
  have q : Po fun t => 2 * lead n t - (av n t * av n t * Bg n t + av n t * av n t * av n t) :=
    ((lead_po h0 h1).smul 2).sub (((a.mul a).mul (b_po h0 h1)).add ((a.mul a).mul a))
  have d : ∀ s, HasDerivAt (fun s => ex s *
      (2 * lead n s - (av n s * av n s * Bg n s + av n s * av n s * av n s)))
      (2 * (ex s * (av n s * av n s)) * (s ^ n - 2 * av n s)) s := fun s =>
    ((ex_deriv s).mul (((lead_der h0 h1 s).const_mul 2).sub
      ((((da s).mul (da s)).mul (b_deriv h0 s)).add (((da s).mul (da s)).mul (da s))))).congr_deriv
      (by simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, pab]; ring)
  have m : AntitoneOn (fun s => ex s *
      (2 * lead n s - (av n s * av n s * Bg n s + av n s * av n s * av n s))) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (ex_cont.mul q.1).continuousOn
      (fun s _ => (d s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(d s).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg two_pos.le (mul_nonneg (ex_pos s).le (mul_self_nonneg _)))
      (by linarith [av_two h0 h1 (mem_Ioi.mp hs).le])
  have g := le_of_tendsto q.tendsto (by
    filter_upwards [eventually_ge_atTop t] with s hs
    exact m (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hs)) hs)
  have := nonneg_of_mul_nonneg_right g (ex_pos t)
  linarith

/-- The coefficient of ρ⁵. -/
noncomputable def cThree (n t : ℝ) : ℝ :=
  t ^ n * (-8 * (av n t * lagg n t) + -8 * (lead n t * Bg n t) +
    4 * (av n t * av n t * (Bg n t * Bg n t)))

theorem cThree_po (h0 : 0 < n) (h1 : n < 1) : Po (cThree n) := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  exact (p_po h0 h1).mul ((((a.mul (lagg_po h0 h1)).smul _).add
    (((lead_po h0 h1).mul b).smul _)).add (((a.mul a).mul (b.mul b)).smul _))

theorem int_three (h0 : 0 < n) (h1 : n < 1) :
    ∫ t in Ioi (0 : ℝ), ex t * cThree n t ≤ -8 * Kg n ^ 2 * intB n := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have p := p_po h0 h1
  have da := av_deriv (n := n) h0
  have q : Po fun t => -8 * (t ^ n * (av n t * lagg n t)) +
      4 * (t ^ n * (av n t * av n t * av n t * Bg n t)) :=
    ((p.mul (a.mul (lagg_po h0 h1))).smul _).add ((p.mul (((a.mul a).mul a).mul b)).smul _)
  have h := ftc (f := fun t => 4 * (av n t * av n t * lagg n t))
    (((a.mul a).mul (lagg_po h0 h1)).smul _) q
    (fun t => (((da t).mul (da t)).mul (lagg_der h0 h1 t)).const_mul _)
    (fun t => by simp only [Pi.mul_apply, pab]; ring)
  have z : lagg n 0 = 0 := by
    unfold lagg
    rw [intervalIntegral.integral_same, mul_zero]
  have i := (pab_po h0 h1).integrable
  have m : ∫ t in Ioi (0 : ℝ), ex t * cThree n t ≤ ∫ t in Ioi (0 : ℝ),
      (ex t * (-8 * (t ^ n * (av n t * lagg n t)) +
        4 * (t ^ n * (av n t * av n t * av n t * Bg n t))) - 8 * Kg n ^ 2 * (ex t * pab n t)) :=
    setIntegral_mono_on (cThree_po h0 h1).integrable
    (Integrable.sub q.integrable (Integrable.const_mul i (8 * Kg n ^ 2))) measurableSet_Ioi
    fun t ht => by
      have t0 := (mem_Ioi.mp ht).le
      have k0 := K_pos h0
      have g := av_ge h0 h1 t0
      have b0 := B_nonneg h0 t0
      have p0 := Real.rpow_nonneg t0 n
      have x0 := ex_pos t
      have s : Kg n ^ 2 ≤ av n t * av n t := by nlinarith
      have w : 0 ≤ ex t * (t ^ n * Bg n t) := mul_nonneg x0.le (mul_nonneg p0 b0)
      have l1 := mul_le_mul_of_nonneg_left (lead_ge h0 h1 t0) w
      have l2 := mul_le_mul_of_nonneg_left s (mul_nonneg w (k0.le.trans g))
      show ex t * cThree n t ≤ ex t * (-8 * (t ^ n * (av n t * lagg n t)) +
        4 * (t ^ n * (av n t * av n t * av n t * Bg n t))) - 8 * Kg n ^ 2 * (ex t * pab n t)
      unfold cThree pab
      linarith
  rw [integral_sub q.integrable (Integrable.const_mul i _), integral_const_mul, h, z,
    ← intB_eq h0 h1] at m
  linarith

/-! ### The chain -/

theorem rot_ne : rot n ≠ 0 := Complex.exp_ne_zero _

theorem rotI_inv : rotI n = (rot n)⁻¹ := eq_inv_of_mul_eq_one_right (rot_mul_rotI n)

theorem oneZ_real (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) : oneZ n t =
    ((2 * Kg n * (ex t * av n t) : ℝ) : ℂ) + rot n ^ 2 * ((2 * (av n t * Bg n t) : ℝ) : ℂ) := by
  rw [oneZ_eq, ← av_eq h0 h1 ht, show Cg n t = ex t * Kg n from rfl, rotI_inv]
  have r := rot_ne (n := n)
  push_cast
  field_simp

/-- K e^(2t) ∫_t^∞ e^(−4y) p a = K e^(−2t) a² / 2. -/
theorem lead_low (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    Real.exp (2 * t) * ((∫ y in Ioi (0 : ℝ), ex y * (ex y * (y ^ n * av n y))) -
      ∫ y in (0 : ℝ)..t, ex y * (ex y * (y ^ n * av n y))) = ex t * (av n t * av n t) / 2 := by
  have c : Continuous fun y => ex y * (ex y * (y ^ n * av n y)) :=
    ex_cont.mul (Po.expo.mul ((p_po h0 h1).mul (av_po h0 h1))).1
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun y => -(1 / 2) * (ex y * ex y * (av n y * av n y)))
    (f' := fun y => ex y * (ex y * (y ^ n * av n y)))
    (fun y _ => ((((ex_deriv y).mul (ex_deriv y)).mul
      ((av_deriv h0 y).mul (av_deriv h0 y))).const_mul _).congr_deriv
      (by simp only [Pi.mul_apply]; ring)) (c.intervalIntegrable 0 t)
  rw [int_pa h0 h1, v]
  simp only [ex_zero, av_zero]
  linear_combination (ex t * (av n t * av n t) / 2) * ex_mul_exp t

theorem oneW_real (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) : oneW n t =
    2 * rot n * (((Kg n * (ex t * (av n t * av n t)) : ℝ) : ℂ) +
      rot n ^ 2 * ((2 * lead n t : ℝ) : ℂ)) := by
  have q1 : Po fun y => ex y * (y ^ n * av n y) := Po.expo.mul ((p_po h0 h1).mul (av_po h0 h1))
  have i1 : Integrable (fun x : ℝ =>
      ((2 * Kg n * (ex x * (ex (t + x) * ((t + x) ^ n * av n (t + x)))) : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.ofReal (Integrable.const_mul (tail_int q1 ht) (2 * Kg n))
  have i2 : Integrable (fun x : ℝ => rot n ^ 2 * ((2 * (ex x * pab n (t + x)) : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.const_mul (Integrable.ofReal
      (Integrable.const_mul (tail_int (pab_po h0 h1) ht) 2)) _
  have g : oneW n t = 2 * rot n * ∫ x in Ioi (0 : ℝ),
      ((Real.exp (-(2 * x)) * (t + x) ^ n : ℝ) : ℂ) * oneZ n (t + x) := rfl
  have e : ∫ x in Ioi (0 : ℝ), ((Real.exp (-(2 * x)) * (t + x) ^ n : ℝ) : ℂ) * oneZ n (t + x) =
      ∫ x in Ioi (0 : ℝ),
        (((2 * Kg n * (ex x * (ex (t + x) * ((t + x) ^ n * av n (t + x)))) : ℝ) : ℂ) +
        rot n ^ 2 * ((2 * (ex x * pab n (t + x)) : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    show ((Real.exp (-(2 * x)) * (t + x) ^ n : ℝ) : ℂ) * oneZ n (t + x) = _
    rw [oneZ_real h0 h1 (by linarith [mem_Ioi.mp hx]), show Real.exp (-(2 * x)) = ex x from rfl]
    unfold pab
    push_cast
    ring
  rw [g, e, integral_add i1 i2, integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal, integral_const_mul, integral_const_mul, tail_eq q1 ht,
    tail_eq (pab_po h0 h1) ht, lead_low h0 h1]
  unfold lead
  push_cast
  ring

theorem oneS_real (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) : oneS n t =
    (ex t : ℂ) * (4 * rotI n ^ 3 * (intB n : ℂ) + 4 * rotI n * (intC n : ℂ) +
      4 * rot n * ((Kg n * mid n t : ℝ) : ℂ)) + 4 * rot n ^ 3 * (lagg n t : ℂ) := by
  have a := av_po h0 h1
  have c1 : Continuous fun y => 2 * Kg n * (y ^ n * av n y) :=
    continuous_const.mul ((p_po h0 h1).mul a).1
  have c2 : Continuous fun y => 2 * (Real.exp (2 * y) * pab n y) :=
    continuous_const.mul (Continuous.mul (by fun_prop) (pab_po h0 h1).1)
  have g : oneS n t = ((Real.exp (-(2 * t)) : ℝ) : ℂ) * (starRingEnd ℂ (oneW n 0) +
      2 * rot n * ∫ y in (0 : ℝ)..t, ((Real.exp (2 * y) * y ^ n : ℝ) : ℂ) * oneZ n y) := rfl
  have e : ∫ y in (0 : ℝ)..t, ((Real.exp (2 * y) * y ^ n : ℝ) : ℂ) * oneZ n y =
      ∫ y in (0 : ℝ)..t, (((2 * Kg n * (y ^ n * av n y) : ℝ) : ℂ) +
        rot n ^ 2 * ((2 * (Real.exp (2 * y) * pab n y) : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le ht] at hy
    show ((Real.exp (2 * y) * y ^ n : ℝ) : ℂ) * oneZ n y = _
    rw [oneZ_real h0 h1 hy.1]
    have x : ((ex y : ℝ) : ℂ) * ((Real.exp (2 * y) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ex_mul_exp, Complex.ofReal_one]
    unfold pab
    simp only [Complex.ofReal_mul]
    linear_combination (((2 : ℝ) : ℂ) * (Kg n : ℂ) * ((y ^ n : ℝ) : ℂ) * (av n y : ℂ)) * x
  have i1 : IntervalIntegrable (fun y : ℝ => ((2 * Kg n * (y ^ n * av n y) : ℝ) : ℂ)) volume 0 t :=
    (Complex.continuous_ofReal.comp c1).intervalIntegrable 0 t
  have i2 : IntervalIntegrable (fun y : ℝ =>
      rot n ^ 2 * ((2 * (Real.exp (2 * y) * pab n y) : ℝ) : ℂ)) volume 0 t :=
    (continuous_const.mul (Complex.continuous_ofReal.comp c2)).intervalIntegrable 0 t
  rw [g, e, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, chain_three h0 h1, rotI_eq]
  unfold uThree lagg mid
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, map_ofNat,
    show Real.exp (-(2 * t)) = ex t from rfl]
  push_cast
  ring

/-- 2 p z₂ ordered by powers of ρ. -/
theorem twoZ_real (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) :
    2 * rot n * (((t ^ n : ℝ) : ℂ) * twoZ n t) =
      rotI n * ((-8 * intB n * (ex t * (t ^ n * av n t)) : ℝ) : ℂ) +
      rot n * ((-8 * intC n * (ex t * (t ^ n * av n t)) : ℝ) : ℂ) +
      rot n ^ 3 * ((Kg n * cTwo n t : ℝ) : ℂ) + rot n ^ 5 * ((cThree n t : ℝ) : ℂ) := by
  have g : twoZ n t = (zeroW n t * oneS n t + oneW n t * zeroS n t + oneZ n t ^ 2) / 2 := rfl
  rw [g, oneS_real h0 h1 ht, oneW_real h0 h1 ht, oneZ_real h0 h1 ht, zeroW_eq, zeroS_eq,
    ← av_eq h0 h1 ht, show Cg n t = ex t * Kg n from rfl, rotI_inv]
  have r := rot_ne (n := n)
  unfold cTwo cThree
  push_cast
  field_simp
  ring

/-- u₅ for 0 < n < 1, with the last number as an integral. -/
theorem uFive_eq (h0 : 0 < n) (h1 : n < 1) :
    uFive n = rotI n * ((-4 * Kg n ^ 2 * intB n : ℝ) : ℂ) + rot n * ((-2 * Kg n ^ 5 : ℝ) : ℂ) +
      rot n ^ 3 * ((-8 * Kg n ^ 2 * intB n : ℝ) : ℂ) +
      rot n ^ 5 * ((∫ t in Ioi (0 : ℝ), ex t * cThree n t : ℝ) : ℂ) := by
  have q1 : Po fun y => ex y * (y ^ n * av n y) := Po.expo.mul ((p_po h0 h1).mul (av_po h0 h1))
  have j0 : Integrable (fun x : ℝ =>
      rotI n * ((-8 * intB n * (ex x * (ex x * (x ^ n * av n x))) : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.const_mul (Integrable.ofReal (Integrable.const_mul q1.integrable (-8 * intB n))) _
  have j1 : Integrable (fun x : ℝ =>
      rot n * ((-8 * intC n * (ex x * (ex x * (x ^ n * av n x))) : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.const_mul (Integrable.ofReal (Integrable.const_mul q1.integrable (-8 * intC n))) _
  have j2 : Integrable (fun x : ℝ =>
      rot n ^ 3 * ((Kg n * (ex x * cTwo n x) : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.const_mul (Integrable.ofReal (Integrable.const_mul (cTwo_po h0 h1).integrable (Kg n))) _
  have j3 : Integrable (fun x : ℝ =>
      rot n ^ 5 * ((ex x * cThree n x : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.const_mul (Integrable.ofReal (cThree_po h0 h1).integrable) _
  have j01 : Integrable (fun x : ℝ =>
      rotI n * ((-8 * intB n * (ex x * (ex x * (x ^ n * av n x))) : ℝ) : ℂ) +
      rot n * ((-8 * intC n * (ex x * (ex x * (x ^ n * av n x))) : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) := j0.add j1
  have j02 : Integrable (fun x : ℝ =>
      rotI n * ((-8 * intB n * (ex x * (ex x * (x ^ n * av n x))) : ℝ) : ℂ) +
      rot n * ((-8 * intC n * (ex x * (ex x * (x ^ n * av n x))) : ℝ) : ℂ) +
      rot n ^ 3 * ((Kg n * (ex x * cTwo n x) : ℝ) : ℂ))
      (volume.restrict (Ioi (0 : ℝ))) := j01.add j2
  have g : uFive n = 2 * rot n * ∫ x in Ioi (0 : ℝ),
      ((Real.exp (-(2 * x)) * (0 + x) ^ n : ℝ) : ℂ) * twoZ n (0 + x) := rfl
  have e : ∫ x in Ioi (0 : ℝ), 2 * rot n *
      (((Real.exp (-(2 * x)) * (0 + x) ^ n : ℝ) : ℂ) * twoZ n (0 + x)) =
      ∫ x in Ioi (0 : ℝ),
        (rotI n * ((-8 * intB n * (ex x * (ex x * (x ^ n * av n x))) : ℝ) : ℂ) +
        rot n * ((-8 * intC n * (ex x * (ex x * (x ^ n * av n x))) : ℝ) : ℂ) +
        rot n ^ 3 * ((Kg n * (ex x * cTwo n x) : ℝ) : ℂ) +
        rot n ^ 5 * ((ex x * cThree n x : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have z := twoZ_real h0 h1 (mem_Ioi.mp hx).le
    show 2 * rot n * (((Real.exp (-(2 * x)) * (0 + x) ^ n : ℝ) : ℂ) * twoZ n (0 + x)) = _
    rw [zero_add, show Real.exp (-(2 * x)) = ex x from rfl]
    simp only [Complex.ofReal_mul] at z ⊢
    linear_combination (ex x : ℂ) * z
  rw [g, ← integral_const_mul, e, integral_add j02 j3, integral_add j01 j2,
    integral_add j0 j1]
  simp only [integral_const_mul, integral_complex_ofReal]
  rw [int_pa h0 h1, int_two h0 h1, intC_eq h0 h1]
  push_cast
  ring

/-- u₅ for 0 < n < 1. -/
theorem uFive_form (h0 : 0 < n) (h1 : n < 1) : ∃ d : ℝ, d ≤ -8 * Kg n ^ 2 * intB n ∧
    uFive n = rotI n * ((-4 * Kg n ^ 2 * intB n : ℝ) : ℂ) + rot n * ((-2 * Kg n ^ 5 : ℝ) : ℂ) +
      rot n ^ 3 * ((-8 * Kg n ^ 2 * intB n : ℝ) : ℂ) + rot n ^ 5 * (d : ℂ) :=
  ⟨_, int_three h0 h1, uFive_eq h0 h1⟩

end

/-! ### The signs at n = 1/5, 2/5, 3/5, 4/5 -/

/-- All four numbers are multiples of y = K² I₁ up to the bounds. -/
theorem uFive_box {n : ℝ} (h0 : 0 < n) (h1 : n < 1) : ∃ y k d : ℝ, 0 < y ∧ 0 < k ∧ k ≤ 2 * y ∧
    d ≤ -8 * y ∧
    (uFive n).re = Real.cos (Real.pi * n / 2) * (-4 * y) + Real.cos (Real.pi * n / 2) * (-2 * k) +
      Real.cos (3 * (Real.pi * n / 2)) * (-8 * y) + Real.cos (5 * (Real.pi * n / 2)) * d ∧
    (uFive n).im = Real.sin (Real.pi * n / 2) * (-4 * y) - Real.sin (Real.pi * n / 2) * (-2 * k) -
      Real.sin (3 * (Real.pi * n / 2)) * (-8 * y) - Real.sin (5 * (Real.pi * n / 2)) * d := by
  obtain ⟨d, hd, e⟩ := uFive_form h0 h1
  have k0 := K_pos h0
  have i := intB_ge h0 h1
  have k3 := pow_pos k0 3
  have k2 := pow_pos k0 2
  have r5 : rot n ^ 5 = (⟨Real.cos (5 * (Real.pi * n / 2)),
      -Real.sin (5 * (Real.pi * n / 2))⟩ : ℂ) := by
    rw [← exp_negI, rot, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ri : rotI n = (⟨Real.cos (Real.pi * n / 2), Real.sin (Real.pi * n / 2)⟩ : ℂ) := by
    rw [rotI_eq, rot_form]
    apply Complex.ext <;> simp
  refine ⟨Kg n ^ 2 * intB n, Kg n ^ 5, d, mul_pos k2 (by linarith), pow_pos k0 5, ?_,
    by linarith, ?_, ?_⟩
  · have m := mul_le_mul_of_nonneg_left i k2.le
    linarith
  · rw [e, ri, r5, rot3_form, rot_form]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [e, ri, r5, rot3_form, rot_form]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Im u₅ > 0 at n = 1/5. -/
theorem fifth1_pos : 0 < (uFive (1 / 5)).im := by
  obtain ⟨y, k, d, y0, k0, ky, dy, -, e⟩ := uFive_box (n := 1 / 5) (by norm_num) (by norm_num)
  have pi := Real.pi_pos
  rw [e, show 5 * (Real.pi * (1 / 5) / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have s0 : 0 < Real.sin (Real.pi * (1 / 5) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s1 := Real.sin_le_one (Real.pi * (1 / 5) / 2)
  have s3 : 0 < Real.sin (3 * (Real.pi * (1 / 5) / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have m1 := mul_le_mul_of_nonneg_right s1 y0.le
  have m2 := mul_pos s0 k0
  have m3 := mul_pos s3 y0
  linarith

/-- Re u₅ > 0 at n = 2/5. -/
theorem fifth2_pos : 0 < (uFive (2 / 5)).re := by
  obtain ⟨y, k, d, y0, k0, ky, dy, e, -⟩ := uFive_box (n := 2 / 5) (by norm_num) (by norm_num)
  have pi := Real.pi_pos
  rw [e, show 5 * (Real.pi * (2 / 5) / 2) = Real.pi by ring, Real.cos_pi]
  have c0 : 0 < Real.cos (Real.pi * (2 / 5) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c1 := Real.cos_le_one (Real.pi * (2 / 5) / 2)
  have c3 : Real.cos (3 * (Real.pi * (2 / 5) / 2)) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have m1 := mul_le_mul_of_nonneg_right c1 y0.le
  have m2 := mul_le_mul_of_nonneg_left ky c0.le
  have m3 := mul_neg_of_neg_of_pos c3 y0
  linarith

/-- Im u₅ < 0 at n = 3/5. -/
theorem fifth3_neg : (uFive (3 / 5)).im < 0 := by
  obtain ⟨y, k, d, y0, k0, ky, dy, -, e⟩ := uFive_box (n := 3 / 5) (by norm_num) (by norm_num)
  have pi := Real.pi_pos
  rw [e, show 5 * (Real.pi * (3 / 5) / 2) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_two, show 3 * (Real.pi * (3 / 5) / 2) = Real.pi - Real.pi / 10 by ring,
    Real.sin_pi_sub]
  have s0 : 0 < Real.sin (Real.pi * (3 / 5) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s3 : Real.sin (Real.pi / 10) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
  have m2 := mul_le_mul_of_nonneg_left ky s0.le
  have m3 := mul_lt_mul_of_pos_right s3 y0
  linarith

/-- Re u₅ < 0 at n = 4/5. -/
theorem fifth4_neg : (uFive (4 / 5)).re < 0 := by
  obtain ⟨y, k, d, y0, k0, ky, dy, e, -⟩ := uFive_box (n := 4 / 5) (by norm_num) (by norm_num)
  have pi := Real.pi_pos
  rw [e, show 5 * (Real.pi * (4 / 5) / 2) = 2 * Real.pi by ring, Real.cos_two_pi]
  have c0 : 0 < Real.cos (Real.pi * (4 / 5) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have c3 := Real.neg_one_le_cos (3 * (Real.pi * (4 / 5) / 2))
  have m1 := mul_pos c0 y0
  have m2 := mul_pos c0 k0
  have m3 := mul_le_mul_of_nonneg_right c3 y0.le
  linarith

end FHTNum
