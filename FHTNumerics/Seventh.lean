import FHTNumerics.Fifth

/-!
# u₇ in closed form, up to one number with a known bound

For 0 < n < 1, with ρ, K, I₁ and d as in `FHTNumerics.Fifth` and D = −d,

  u₇ = K² D ρ⁻³ + 8 K⁴ I₁ ρ⁻¹ + (2 K⁷ + 16 K I₁²) ρ + 12 K⁴ I₁ ρ³ + (8 K I₁² + 2 K² D) ρ⁵ + g ρ⁷,

  g ≥ 5/2 K² D,  D ≥ 8 K² I₁,  K D ≥ 12 I₁²   (`uSeven_eq`, `gSeven_ge`, `dFive_ge`, `dFive_sq`).

As for u₅, integration by parts does everything; no numerical value is needed for the signs.
-/

namespace FHTNum
open Set MeasureTheory Filter Topology

theorem Po.pow {f : ℝ → ℝ} (hf : Po f) (k : ℕ) : Po fun t => f t ^ k := by
  induction k with
  | zero => simpa using Po.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

/-- Proves `Po` for polynomials in functions with `Po` in the context. -/
macro "po" : tactic => `(tactic| with_reducible repeat first
  | assumption
  | exact Po.const _
  | apply Po.add
  | apply Po.sub
  | apply Po.mul
  | apply Po.pow)

/-- Differentiates polynomials in functions with a derivative in the context. -/
macro "dr" : tactic => `(tactic| with_reducible repeat first
  | assumption
  | exact hasDerivAt_const _ _
  | apply HasDerivAt.fun_add
  | apply HasDerivAt.fun_sub
  | apply HasDerivAt.fun_mul
  | apply HasDerivAt.fun_pow)

/-- e^(2t) ∫_t^∞ e^(−2y) g = −f(t) if f' − 2 f = g. -/
theorem ftc_tail {f g : ℝ → ℝ} (hf : Po f) (hg : Po g)
    (hd : ∀ t, HasDerivAt f (g t + 2 * f t) t) (t : ℝ) :
    Real.exp (2 * t) * ((∫ y in Ioi (0 : ℝ), ex y * g y) - ∫ y in (0 : ℝ)..t, ex y * g y) =
      -f t := by
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun y => ex y * f y) (f' := fun y => ex y * g y)
    (fun y _ => ((ex_deriv y).fun_mul (hd y)).congr_deriv (by ring))
    ((ex_cont.mul hg.1).intervalIntegrable 0 t)
  rw [ftc hf hg hd (fun t => by ring), v, ex_zero]
  linear_combination (-(f t)) * ex_mul_exp t

section
variable {n : ℝ}

/-- −d, the number in the coefficient of ρ⁵ of u₅. -/
noncomputable def dFive (n : ℝ) : ℝ := -∫ t in Ioi (0 : ℝ), ex t * cThree n t

/-- ∫₀^t p b. -/
noncomputable def qq (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, y ^ n * Bg n y

/-- e^(2t) ∫_t^∞ e^(−2y) `cThree`. -/
noncomputable def tl (n t : ℝ) : ℝ :=
  Real.exp (2 * t) * ((∫ y in Ioi (0 : ℝ), ex y * cThree n y) - ∫ y in (0 : ℝ)..t, ex y * cThree n y)

/-- e^(−2t) ∫₀^t e^(2y) `cThree`. -/
noncomputable def lg (n t : ℝ) : ℝ := ex t * ∫ y in (0 : ℝ)..t, Real.exp (2 * y) * cThree n y

/-- e^(2t) `cTwo`. -/
noncomputable def hTwo (n t : ℝ) : ℝ :=
  t ^ n * (-8 * (av n t * mid n t) + 4 * (av n t ^ 2 * Bg n t) - 8 * lead n t)

noncomputable def mTwo (n t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, hTwo n y

theorem qq_po (h0 : 0 < n) (h1 : n < 1) : Po (qq n) := ((p_po h0 h1).mul (b_po h0 h1)).prim

theorem qq_der (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : HasDerivAt (qq n) (t ^ n * Bg n t) t :=
  prim_deriv ((p_po h0 h1).mul (b_po h0 h1)).1 t

theorem hTwo_po (h0 : 0 < n) (h1 : n < 1) : Po (hTwo n) := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have m := mid_po h0 h1
  have l := lead_po h0 h1
  unfold hTwo
  po

theorem qq_zero : qq n 0 = 0 := intervalIntegral.integral_same
theorem mid_zero : mid n 0 = 0 := intervalIntegral.integral_same
theorem mTwo_zero : mTwo n 0 = 0 := intervalIntegral.integral_same
theorem lagg_zero : lagg n 0 = 0 := by simp [lagg]
theorem lg_zero : lg n 0 = 0 := by simp [lg]
theorem tl_zero : tl n 0 = -dFive n := by simp [tl, dFive]

/-! ### Bounds for D -/

theorem d_int (h0 : 0 < n) (h1 : n < 1) : dFive n = ∫ t in Ioi (0 : ℝ),
    ex t * (8 * (t ^ n * av n t * Bg n t * qq n t) + 2 * (t ^ n * av n t ^ 2 * Bg n t ^ 2)) := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have q := qq_po h0 h1
  have c := cThree_po h0 h1
  have g1 : Po fun t => 8 * (t ^ n * av n t * Bg n t * qq n t) +
      2 * (t ^ n * av n t ^ 2 * Bg n t ^ 2) := by po
  have g : Po fun t => 8 * (t ^ n * av n t * Bg n t * qq n t) +
      2 * (t ^ n * av n t ^ 2 * Bg n t ^ 2) + cThree n t := by po
  have h := ftc (f := fun t => 4 * (av n t ^ 2 * lagg n t) - 8 * (lead n t * qq n t) -
      2 * (av n t ^ 3 * Bg n t ^ 2)) (d := fun t => 8 * (t ^ n * av n t * Bg n t * qq n t) +
      2 * (t ^ n * av n t ^ 2 * Bg n t ^ 2) + cThree n t + 2 * (4 * (av n t ^ 2 * lagg n t) -
      8 * (lead n t * qq n t) - 2 * (av n t ^ 3 * Bg n t ^ 2))) (by po) g (fun t => by
    have a' := av_deriv h0 t
    have b' := b_deriv h0 t
    have l' := lead_der h0 h1 t
    have r' := lagg_der h0 h1 t
    have q' := qq_der h0 h1 t
    refine HasDerivAt.congr_deriv (by dr) ?_
    unfold cThree pab
    push_cast
    ring) (fun t => by ring)
  have e : ∫ t in Ioi (0 : ℝ), ex t * (8 * (t ^ n * av n t * Bg n t * qq n t) +
      2 * (t ^ n * av n t ^ 2 * Bg n t ^ 2) + cThree n t) =
      ∫ t in Ioi (0 : ℝ), (ex t * (8 * (t ^ n * av n t * Bg n t * qq n t) +
      2 * (t ^ n * av n t ^ 2 * Bg n t ^ 2)) + ex t * cThree n t) := by
    congr 1
    funext t
    ring
  rw [e, integral_add g1.integrable c.integrable] at h
  simp only [qq_zero, lagg_zero, b_zero] at h
  unfold dFive
  linarith

theorem dFive_ge (h0 : 0 < n) (h1 : n < 1) : 8 * Kg n ^ 2 * intB n ≤ dFive n := by
  have := int_three h0 h1
  unfold dFive
  linarith

/-- K D ≥ 12 I₁², by the Cauchy–Schwarz inequality. -/
theorem dFive_sq (h0 : 0 < n) (h1 : n < 1) : 12 * intB n ^ 2 ≤ Kg n * dFive n := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have r := lagg_po h0 h1
  have w := pab_po h0 h1
  have c := cThree_po h0 h1
  have k0 := K_pos h0
  obtain ⟨m, hm⟩ : ∃ m, m = intB n / Kg n := ⟨_, rfl⟩
  have g : Po fun t => -8 * (t ^ n * av n t * lagg n t) + 4 * (t ^ n * av n t ^ 3 * Bg n t) +
      -4 * (2 * (t ^ n * av n t ^ 3 * Bg n t) - 3 * (t ^ n * av n t ^ 2 * Bg n t ^ 2)) := by po
  have h := ftc (f := fun t => 4 * (av n t ^ 2 * lagg n t) + -4 * (av n t ^ 3 * Bg n t ^ 2))
    (g := fun t => -8 * (t ^ n * av n t * lagg n t) + 4 * (t ^ n * av n t ^ 3 * Bg n t) +
      -4 * (2 * (t ^ n * av n t ^ 3 * Bg n t) - 3 * (t ^ n * av n t ^ 2 * Bg n t ^ 2)))
    (d := fun t => -8 * (t ^ n * av n t * lagg n t) + 4 * (t ^ n * av n t ^ 3 * Bg n t) +
      -4 * (2 * (t ^ n * av n t ^ 3 * Bg n t) - 3 * (t ^ n * av n t ^ 2 * Bg n t ^ 2)) +
      2 * (4 * (av n t ^ 2 * lagg n t) + -4 * (av n t ^ 3 * Bg n t ^ 2))) (by po) g (fun t => by
    have a' := av_deriv h0 t
    have b' := b_deriv h0 t
    have r' := lagg_der h0 h1 t
    refine HasDerivAt.congr_deriv (by dr) ?_
    unfold pab
    push_cast
    ring) (fun t => by ring)
  have i1 := c.integrable
  have i2 := g.integrable
  have i3 := w.integrable
  have i4 := p.integrable
  have n0 : 0 ≤ ∫ t in Ioi (0 : ℝ), (ex t * (-8 * (t ^ n * av n t * lagg n t) +
      4 * (t ^ n * av n t ^ 3 * Bg n t) + -4 * (2 * (t ^ n * av n t ^ 3 * Bg n t) -
      3 * (t ^ n * av n t ^ 2 * Bg n t ^ 2))) - ex t * cThree n t - 24 * m * (ex t * pab n t) +
      12 * m ^ 2 * (ex t * t ^ n)) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have t0 := (mem_Ioi.mp ht).le
    have x0 := (ex_pos t).le
    have p0 := Real.rpow_nonneg t0 n
    have b0 := B_nonneg h0 t0
    have l := mul_nonneg (mul_nonneg (mul_nonneg x0 p0) b0) (sub_nonneg.2 (lead_ge h0 h1 t0))
    have s := mul_nonneg (mul_nonneg x0 p0) (sq_nonneg (av n t * Bg n t - m))
    unfold cThree pab
    linarith
  have e : ∫ t in Ioi (0 : ℝ), (ex t * (-8 * (t ^ n * av n t * lagg n t) +
      4 * (t ^ n * av n t ^ 3 * Bg n t) + -4 * (2 * (t ^ n * av n t ^ 3 * Bg n t) -
      3 * (t ^ n * av n t ^ 2 * Bg n t ^ 2))) - ex t * cThree n t - 24 * m * (ex t * pab n t) +
      12 * m ^ 2 * (ex t * t ^ n)) = 0 + dFive n - 24 * m * intB n + 12 * m ^ 2 * Kg n := by
    have j1 : Integrable (fun t => ex t * (-8 * (t ^ n * av n t * lagg n t) +
      4 * (t ^ n * av n t ^ 3 * Bg n t) + -4 * (2 * (t ^ n * av n t ^ 3 * Bg n t) -
      3 * (t ^ n * av n t ^ 2 * Bg n t ^ 2))) - ex t * cThree n t)
      (volume.restrict (Ioi (0 : ℝ))) := Integrable.sub i2 i1
    have j3 : Integrable (fun t => 24 * m * (ex t * pab n t)) (volume.restrict (Ioi (0 : ℝ))) :=
      Integrable.const_mul i3 _
    have j2 : Integrable (fun t => ex t * (-8 * (t ^ n * av n t * lagg n t) +
      4 * (t ^ n * av n t ^ 3 * Bg n t) + -4 * (2 * (t ^ n * av n t ^ 3 * Bg n t) -
      3 * (t ^ n * av n t ^ 2 * Bg n t ^ 2))) - ex t * cThree n t - 24 * m * (ex t * pab n t))
      (volume.restrict (Ioi (0 : ℝ))) := Integrable.sub j1 j3
    rw [integral_add j2 (Integrable.const_mul i4 _), integral_sub j1 j3, integral_sub i2 i1, h,
      integral_const_mul, integral_const_mul, ← intB_eq h0 h1]
    simp only [lagg_zero, b_zero]
    rw [show ∫ t in Ioi (0 : ℝ), ex t * t ^ n = Kg n from rfl]
    unfold dFive
    ring
  rw [e] at n0
  have mk : m * Kg n = intB n := by
    rw [hm]
    exact div_mul_cancel₀ _ k0.ne'
  have := mul_nonneg k0.le n0
  have z : Kg n * (0 + dFive n - 24 * m * intB n + 12 * m ^ 2 * Kg n) =
      Kg n * dFive n - 12 * intB n ^ 2 := by
    rw [← mk]
    ring
  linarith

/-! ### The coefficients of 2 ρ z₃ -/

noncomputable def cA (n t : ℝ) : ℝ := 2 * dFive n * (ex t * (t ^ n * av n t))
noncomputable def cB (n t : ℝ) : ℝ := 16 * intB n * Kg n ^ 2 * (ex t * (t ^ n * av n t))
noncomputable def cC (n t : ℝ) : ℝ := t ^ n * ex t * (16 * intB n * lead n t -
  8 * intB n * (av n t ^ 2 * Bg n t) + 16 * intB n * (av n t * mid n t) + 4 * Kg n ^ 5 * av n t)
noncomputable def cD (n t : ℝ) : ℝ := t ^ n * ex t * (8 * intB n * Kg n ^ 2 * av n t +
  8 * Kg n ^ 3 * lead n t - 4 * Kg n ^ 3 * (av n t ^ 2 * Bg n t) + 8 * Kg n ^ 3 * (av n t * mid n t))
noncomputable def cE (n t : ℝ) : ℝ := t ^ n * ex t * Kg n * (-16 * (lead n t * av n t * Bg n t) +
  16 * (lead n t * mid n t) + 8 * (av n t ^ 3 * Bg n t ^ 2) - 8 * (av n t ^ 2 * Bg n t * mid n t) -
  8 * (av n t ^ 2 * lagg n t) - 2 * (av n t * mTwo n t) - 2 * tl n t)
noncomputable def cF (n t : ℝ) : ℝ := t ^ n * (-16 * (lead n t * av n t * Bg n t ^ 2) +
  16 * (lead n t * lagg n t) + 8 * (av n t ^ 3 * Bg n t ^ 3) - 16 * (av n t ^ 2 * Bg n t * lagg n t) -
  2 * (av n t * lg n t) - 2 * (Bg n t * tl n t))

/-- The number in the coefficient of ρ⁷. -/
noncomputable def gSeven (n : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), ex t * cF n t

theorem tl_po (h0 : 0 < n) (h1 : n < 1) : Po (tl n) := (cThree_po h0 h1).tail
theorem lg_po (h0 : 0 < n) (h1 : n < 1) : Po (lg n) := (cThree_po h0 h1).lag
theorem mTwo_po (h0 : 0 < n) (h1 : n < 1) : Po (mTwo n) := (hTwo_po h0 h1).prim
theorem tl_der (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    HasDerivAt (tl n) (2 * tl n t - cThree n t) t := lead_deriv (cThree_po h0 h1).1 _ t
theorem lg_der (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    HasDerivAt (lg n) (cThree n t - 2 * lg n t) t := lag_deriv (cThree_po h0 h1).1 t
theorem mTwo_der (h0 : 0 < n) (h1 : n < 1) (t : ℝ) : HasDerivAt (mTwo n) (hTwo n t) t :=
  prim_deriv (hTwo_po h0 h1).1 t

theorem cA_po (h0 : 0 < n) (h1 : n < 1) : Po (cA n) := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have tt := tl_po h0 h1
  have ll := lg_po h0 h1
  unfold cA
  po

theorem cB_po (h0 : 0 < n) (h1 : n < 1) : Po (cB n) := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have tt := tl_po h0 h1
  have ll := lg_po h0 h1
  unfold cB
  po

theorem cC_po (h0 : 0 < n) (h1 : n < 1) : Po (cC n) := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have tt := tl_po h0 h1
  have ll := lg_po h0 h1
  unfold cC
  po

theorem cD_po (h0 : 0 < n) (h1 : n < 1) : Po (cD n) := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have tt := tl_po h0 h1
  have ll := lg_po h0 h1
  unfold cD
  po

theorem cE_po (h0 : 0 < n) (h1 : n < 1) : Po (cE n) := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have tt := tl_po h0 h1
  have ll := lg_po h0 h1
  unfold cE
  po

theorem cF_po (h0 : 0 < n) (h1 : n < 1) : Po (cF n) := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have tt := tl_po h0 h1
  have ll := lg_po h0 h1
  unfold cF
  po

theorem int_cA (h0 : 0 < n) (h1 : n < 1) :
    ∫ t in Ioi (0 : ℝ), ex t * cA n t = Kg n ^ 2 * dFive n := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have tt := tl_po h0 h1
  have ll := lg_po h0 h1
  have h := ftc (g := cA n) (f := fun t => -dFive n * (av n t ^ 2 * ex t))
    (d := fun t => cA n t + 2 * (-dFive n * (av n t ^ 2 * ex t))) (by po) (cA_po h0 h1) (fun t => by
    have a' := av_deriv h0 t
    have b' := b_deriv h0 t
    have x' := ex_deriv t
    have l' := lead_der h0 h1 t
    have r' := lagg_der h0 h1 t
    have m' := mid_deriv h0 h1 t
    have m2' := mTwo_der h0 h1 t
    have tt' := tl_der h0 h1 t
    have ll' := lg_der h0 h1 t
    refine HasDerivAt.congr_deriv (by dr) ?_
    unfold cA
    push_cast
    ring) (fun t => by ring)
  rw [h]
  simp only [ex_zero, av_zero]
  ring

theorem int_cB (h0 : 0 < n) (h1 : n < 1) :
    ∫ t in Ioi (0 : ℝ), ex t * cB n t = 8 * Kg n ^ 4 * intB n := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have tt := tl_po h0 h1
  have ll := lg_po h0 h1
  have h := ftc (g := cB n) (f := fun t => -8 * intB n * Kg n ^ 2 * (av n t ^ 2 * ex t))
    (d := fun t => cB n t + 2 * (-8 * intB n * Kg n ^ 2 * (av n t ^ 2 * ex t))) (by po) (cB_po h0 h1) (fun t => by
    have a' := av_deriv h0 t
    have b' := b_deriv h0 t
    have x' := ex_deriv t
    have l' := lead_der h0 h1 t
    have r' := lagg_der h0 h1 t
    have m' := mid_deriv h0 h1 t
    have m2' := mTwo_der h0 h1 t
    have tt' := tl_der h0 h1 t
    have ll' := lg_der h0 h1 t
    refine HasDerivAt.congr_deriv (by dr) ?_
    unfold cB
    push_cast
    ring) (fun t => by ring)
  rw [h]
  simp only [ex_zero, av_zero]
  ring

theorem int_cC (h0 : 0 < n) (h1 : n < 1) :
    ∫ t in Ioi (0 : ℝ), ex t * cC n t = 2 * Kg n ^ 7 + 16 * Kg n * intB n ^ 2 := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have tt := tl_po h0 h1
  have ll := lg_po h0 h1
  have h := ftc (g := cC n) (f := fun t => -16 * intB n * (lead n t * av n t * ex t) + 8 * intB n * (av n t ^ 3 * Bg n t * ex t) -
      8 * intB n * (av n t ^ 2 * mid n t * ex t) - 2 * Kg n ^ 5 * (av n t ^ 2 * ex t))
    (d := fun t => cC n t + 2 * (-16 * intB n * (lead n t * av n t * ex t) + 8 * intB n * (av n t ^ 3 * Bg n t * ex t) -
      8 * intB n * (av n t ^ 2 * mid n t * ex t) - 2 * Kg n ^ 5 * (av n t ^ 2 * ex t))) (by po) (cC_po h0 h1) (fun t => by
    have a' := av_deriv h0 t
    have b' := b_deriv h0 t
    have x' := ex_deriv t
    have l' := lead_der h0 h1 t
    have r' := lagg_der h0 h1 t
    have m' := mid_deriv h0 h1 t
    have m2' := mTwo_der h0 h1 t
    have tt' := tl_der h0 h1 t
    have ll' := lg_der h0 h1 t
    refine HasDerivAt.congr_deriv (by dr) ?_
    unfold cC
    unfold pab
    push_cast
    ring) (fun t => by ring)
  rw [h]
  simp only [ex_zero, av_zero, b_zero, mid_zero, lead_zero h0 h1]
  ring

theorem int_cD (h0 : 0 < n) (h1 : n < 1) :
    ∫ t in Ioi (0 : ℝ), ex t * cD n t = 12 * Kg n ^ 4 * intB n := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have tt := tl_po h0 h1
  have ll := lg_po h0 h1
  have h := ftc (g := cD n) (f := fun t => -4 * intB n * Kg n ^ 2 * (av n t ^ 2 * ex t) - 8 * Kg n ^ 3 * (lead n t * av n t * ex t) +
      4 * Kg n ^ 3 * (av n t ^ 3 * Bg n t * ex t) - 4 * Kg n ^ 3 * (av n t ^ 2 * mid n t * ex t))
    (d := fun t => cD n t + 2 * (-4 * intB n * Kg n ^ 2 * (av n t ^ 2 * ex t) - 8 * Kg n ^ 3 * (lead n t * av n t * ex t) +
      4 * Kg n ^ 3 * (av n t ^ 3 * Bg n t * ex t) - 4 * Kg n ^ 3 * (av n t ^ 2 * mid n t * ex t))) (by po) (cD_po h0 h1) (fun t => by
    have a' := av_deriv h0 t
    have b' := b_deriv h0 t
    have x' := ex_deriv t
    have l' := lead_der h0 h1 t
    have r' := lagg_der h0 h1 t
    have m' := mid_deriv h0 h1 t
    have m2' := mTwo_der h0 h1 t
    have tt' := tl_der h0 h1 t
    have ll' := lg_der h0 h1 t
    refine HasDerivAt.congr_deriv (by dr) ?_
    unfold cD
    unfold pab
    push_cast
    ring) (fun t => by ring)
  rw [h]
  simp only [ex_zero, av_zero, b_zero, mid_zero, lead_zero h0 h1]
  ring

theorem int_cE (h0 : 0 < n) (h1 : n < 1) :
    ∫ t in Ioi (0 : ℝ), ex t * cE n t = 8 * Kg n * intB n ^ 2 + 2 * Kg n ^ 2 * dFive n := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have tt := tl_po h0 h1
  have ll := lg_po h0 h1
  have h := ftc (g := cE n) (f := fun t => Kg n * ex t * (-8 * lead n t ^ 2 + 24 * (lead n t * av n t ^ 2 * Bg n t) - 16 * (lead n t * av n t * mid n t) -
      10 * (av n t ^ 4 * Bg n t ^ 2) + 8 * (av n t ^ 3 * Bg n t * mid n t) + 8 * (av n t ^ 3 * lagg n t) + av n t ^ 2 * mTwo n t +
      2 * (av n t * tl n t)))
    (d := fun t => cE n t + 2 * (Kg n * ex t * (-8 * lead n t ^ 2 + 24 * (lead n t * av n t ^ 2 * Bg n t) - 16 * (lead n t * av n t * mid n t) -
      10 * (av n t ^ 4 * Bg n t ^ 2) + 8 * (av n t ^ 3 * Bg n t * mid n t) + 8 * (av n t ^ 3 * lagg n t) + av n t ^ 2 * mTwo n t +
      2 * (av n t * tl n t)))) (by po) (cE_po h0 h1) (fun t => by
    have a' := av_deriv h0 t
    have b' := b_deriv h0 t
    have x' := ex_deriv t
    have l' := lead_der h0 h1 t
    have r' := lagg_der h0 h1 t
    have m' := mid_deriv h0 h1 t
    have m2' := mTwo_der h0 h1 t
    have tt' := tl_der h0 h1 t
    have ll' := lg_der h0 h1 t
    refine HasDerivAt.congr_deriv (by dr) ?_
    unfold cE
    unfold cThree
    unfold hTwo
    unfold pab
    push_cast
    ring) (fun t => by ring)
  rw [h]
  simp only [ex_zero, av_zero, b_zero, mid_zero, lagg_zero, mTwo_zero, tl_zero, lead_zero h0 h1]
  ring

/-! ### The chain up to order 7 -/

theorem int_four {α : Type*} [MeasurableSpace α] {μ : Measure α} {g0 g1 g2 g3 : α → ℝ}
    (i0 : Integrable g0 μ) (i1 : Integrable g1 μ) (i2 : Integrable g2 μ) (i3 : Integrable g3 μ)
    (c0 c1 c2 c3 : ℂ) :
    Integrable (fun x => c0 * (g0 x : ℂ) + c1 * (g1 x : ℂ) + c2 * (g2 x : ℂ) + c3 * (g3 x : ℂ)) μ ∧
    ∫ x, (c0 * (g0 x : ℂ) + c1 * (g1 x : ℂ) + c2 * (g2 x : ℂ) + c3 * (g3 x : ℂ)) ∂μ =
      c0 * ((∫ x, g0 x ∂μ : ℝ) : ℂ) + c1 * ((∫ x, g1 x ∂μ : ℝ) : ℂ) +
      c2 * ((∫ x, g2 x ∂μ : ℝ) : ℂ) + c3 * ((∫ x, g3 x ∂μ : ℝ) : ℂ) := by
  have j0 : Integrable (fun x => c0 * (g0 x : ℂ)) μ := Integrable.const_mul (Integrable.ofReal i0) _
  have j1 : Integrable (fun x => c1 * (g1 x : ℂ)) μ := Integrable.const_mul (Integrable.ofReal i1) _
  have j2 : Integrable (fun x => c2 * (g2 x : ℂ)) μ := Integrable.const_mul (Integrable.ofReal i2) _
  have j3 : Integrable (fun x => c3 * (g3 x : ℂ)) μ := Integrable.const_mul (Integrable.ofReal i3) _
  have j01 : Integrable (fun x => c0 * (g0 x : ℂ) + c1 * (g1 x : ℂ)) μ := j0.add j1
  have j02 : Integrable (fun x => c0 * (g0 x : ℂ) + c1 * (g1 x : ℂ) + c2 * (g2 x : ℂ)) μ :=
    j01.add j2
  refine ⟨j02.add j3, ?_⟩
  rw [integral_add j02 j3, integral_add j01 j2, integral_add j0 j1]
  simp only [integral_const_mul, integral_complex_ofReal]

theorem low_po (h0 : 0 < n) (h1 : n < 1) : Po fun y => ex y * (y ^ n * av n y) :=
  Po.expo.mul ((p_po h0 h1).mul (av_po h0 h1))

theorem tail_two (h0 : 0 < n) (h1 : n < 1) (t : ℝ) :
    Real.exp (2 * t) * ((∫ y in Ioi (0 : ℝ), ex y * cTwo n y) - ∫ y in (0 : ℝ)..t, ex y * cTwo n y) =
      -(4 * (ex t * av n t ^ 2 * mid n t) + 8 * (ex t * av n t * lead n t) -
        4 * (ex t * av n t ^ 3 * Bg n t)) := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have tt := tl_po h0 h1
  have ll := lg_po h0 h1
  refine ftc_tail (f := fun t => 4 * (ex t * av n t ^ 2 * mid n t) +
    8 * (ex t * av n t * lead n t) - 4 * (ex t * av n t ^ 3 * Bg n t)) (by po) (cTwo_po h0 h1)
    (fun t => ?_) t
  have a' := av_deriv h0 t
  have b' := b_deriv h0 t
  have x' := ex_deriv t
  have l' := lead_der h0 h1 t
  have r' := lagg_der h0 h1 t
  have m' := mid_deriv h0 h1 t
  have m2' := mTwo_der h0 h1 t
  have tt' := tl_der h0 h1 t
  have ll' := lg_der h0 h1 t
  refine HasDerivAt.congr_deriv (by dr) ?_
  unfold cTwo pab
  push_cast
  ring

theorem twoW_real (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) : twoW n t =
    rotI n * ((-4 * intB n * (ex t * av n t ^ 2) : ℝ) : ℂ) +
    rot n * ((-2 * Kg n ^ 3 * (ex t * av n t ^ 2) : ℝ) : ℂ) +
    rot n ^ 3 * ((-Kg n * (4 * (ex t * av n t ^ 2 * mid n t) + 8 * (ex t * av n t * lead n t) -
      4 * (ex t * av n t ^ 3 * Bg n t)) : ℝ) : ℂ) + rot n ^ 5 * (tl n t : ℂ) := by
  have q := low_po h0 h1
  have h := (int_four (tail_int q ht) (tail_int q ht) (tail_int (cTwo_po h0 h1) ht)
    (tail_int (cThree_po h0 h1) ht) (rotI n * ((-8 * intB n : ℝ) : ℂ))
    (rot n * ((-8 * intC n : ℝ) : ℂ)) (rot n ^ 3 * (Kg n : ℂ)) (rot n ^ 5)).2
  have g : twoW n t = 2 * rot n * ∫ x in Ioi (0 : ℝ),
      ((Real.exp (-(2 * x)) * (t + x) ^ n : ℝ) : ℂ) * twoZ n (t + x) := rfl
  rw [tail_eq q ht, tail_eq (cTwo_po h0 h1) ht, tail_eq (cThree_po h0 h1) ht, lead_low h0 h1,
    tail_two h0 h1] at h
  rw [g, ← integral_const_mul]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_) (h.trans ?_)
  · have z := twoZ_real h0 h1 (t := t + x) (by linarith [mem_Ioi.mp hx])
    show 2 * rot n * (((Real.exp (-(2 * x)) * (t + x) ^ n : ℝ) : ℂ) * twoZ n (t + x)) = _
    rw [show Real.exp (-(2 * x)) = ex x from rfl]
    simp only [Complex.ofReal_mul] at z ⊢
    linear_combination (ex x : ℂ) * z
  · rw [intC_eq h0 h1]
    unfold tl
    push_cast
    ring

theorem uFive_conj (h0 : 0 < n) (h1 : n < 1) : starRingEnd ℂ (uFive n) =
    rot n * ((-4 * Kg n ^ 2 * intB n : ℝ) : ℂ) + rotI n * ((-2 * Kg n ^ 5 : ℝ) : ℂ) +
      rotI n ^ 3 * ((-8 * Kg n ^ 2 * intB n : ℝ) : ℂ) + rotI n ^ 5 * ((-dFive n : ℝ) : ℂ) := by
  have c : starRingEnd ℂ (rotI n) = rot n := by rw [rotI_eq, Complex.conj_conj]
  rw [uFive_eq h0 h1]
  simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, c, ← rotI_eq]
  unfold dFive
  rw [neg_neg]

theorem twoS_real (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) : twoS n t =
    (ex t : ℂ) * (starRingEnd ℂ (uFive n) + rotI n * ((-8 * intB n * mid n t : ℝ) : ℂ) +
      rot n * ((-4 * Kg n ^ 3 * mid n t : ℝ) : ℂ) + rot n ^ 3 * ((Kg n * mTwo n t : ℝ) : ℂ)) +
      rot n ^ 5 * (lg n t : ℂ) := by
  have k0 : Continuous fun y => y ^ n * av n y := ((p_po h0 h1).mul (av_po h0 h1)).1
  have k3 : Continuous fun y => Real.exp (2 * y) * cThree n y :=
    Continuous.mul (by fun_prop) (cThree_po h0 h1).1
  have on : ∀ f : ℝ → ℝ, Continuous f → Integrable f (volume.restrict (Ioc 0 t)) := fun f hf =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 (hf.intervalIntegrable 0 t)
  have h := (int_four (on _ k0) (on _ k0) (on _ (hTwo_po h0 h1).1) (on _ k3)
    (rotI n * ((-8 * intB n : ℝ) : ℂ)) (rot n * ((-8 * intC n : ℝ) : ℂ))
    (rot n ^ 3 * (Kg n : ℂ)) (rot n ^ 5)).2
  simp only [← intervalIntegral.integral_of_le ht] at h
  have g : twoS n t = ((Real.exp (-(2 * t)) : ℝ) : ℂ) * (starRingEnd ℂ (uFive n) +
      2 * rot n * ∫ y in (0 : ℝ)..t, ((Real.exp (2 * y) * y ^ n : ℝ) : ℂ) * twoZ n y) := rfl
  have e : 2 * rot n * ∫ y in (0 : ℝ)..t, ((Real.exp (2 * y) * y ^ n : ℝ) : ℂ) * twoZ n y =
      ∫ y in (0 : ℝ)..t, (rotI n * ((-8 * intB n : ℝ) : ℂ) * ((y ^ n * av n y : ℝ) : ℂ) +
        rot n * ((-8 * intC n : ℝ) : ℂ) * ((y ^ n * av n y : ℝ) : ℂ) +
        rot n ^ 3 * (Kg n : ℂ) * (hTwo n y : ℂ) +
        rot n ^ 5 * ((Real.exp (2 * y) * cThree n y : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le ht] at hy
    have z := twoZ_real h0 h1 hy.1
    have w : ((ex y : ℝ) : ℂ) * ((Real.exp (2 * y) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ex_mul_exp, Complex.ofReal_one]
    show 2 * rot n * (((Real.exp (2 * y) * y ^ n : ℝ) : ℂ) * twoZ n y) = _
    unfold cTwo at z
    unfold hTwo
    push_cast at z ⊢
    simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat] at z w ⊢
    linear_combination Complex.exp (2 * (y : ℂ)) * z +
      (rotI n * (-8 * (intB n : ℂ)) * (((y ^ n : ℝ) : ℂ) * (av n y : ℂ)) +
       rot n * (-8 * (intC n : ℂ)) * (((y ^ n : ℝ) : ℂ) * (av n y : ℂ)) +
       rot n ^ 3 * (Kg n : ℂ) * (((y ^ n : ℝ) : ℂ) * (-8 * ((av n y : ℂ) * (mid n y : ℂ)) +
         4 * ((av n y : ℂ) ^ 2 * (Bg n y : ℂ)) - 8 * (lead n y : ℂ)))) * w
  rw [g, e, h, intC_eq h0 h1, show Real.exp (-(2 * t)) = ex t from rfl]
  unfold lg mTwo mid
  push_cast
  ring

theorem threeZ_real (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) :
    2 * rot n * (((t ^ n : ℝ) : ℂ) * threeZ n t) =
      (rotI n ^ 3 * (cA n t : ℂ) + rotI n * (cB n t : ℂ) + rot n * (cC n t : ℂ) +
        rot n ^ 3 * (cD n t : ℂ)) + (rot n ^ 5 * (cE n t : ℂ) + rot n ^ 7 * (cF n t : ℂ) +
        0 * (cF n t : ℂ) + 0 * (cF n t : ℂ)) := by
  have g : threeZ n t = (zeroW n t * twoS n t + oneW n t * oneS n t + twoW n t * zeroS n t) / 2 +
      oneZ n t * twoZ n t := rfl
  have g2 : twoZ n t = (zeroW n t * oneS n t + oneW n t * zeroS n t + oneZ n t ^ 2) / 2 := rfl
  rw [g, g2, twoS_real h0 h1 ht, twoW_real h0 h1 ht, uFive_conj h0 h1, oneS_real h0 h1 ht,
    oneW_real h0 h1 ht, oneZ_real h0 h1 ht, zeroW_eq, zeroS_eq, ← av_eq h0 h1 ht,
    show Cg n t = ex t * Kg n from rfl, intC_eq h0 h1, rotI_inv]
  have r := rot_ne (n := n)
  unfold cA cB cC cD cE cF
  push_cast
  field_simp
  ring

/-- u₇ for 0 < n < 1. -/
theorem uSeven_eq (h0 : 0 < n) (h1 : n < 1) : uSeven n =
    rotI n ^ 3 * ((Kg n ^ 2 * dFive n : ℝ) : ℂ) + rotI n * ((8 * Kg n ^ 4 * intB n : ℝ) : ℂ) +
    rot n * ((2 * Kg n ^ 7 + 16 * Kg n * intB n ^ 2 : ℝ) : ℂ) +
    rot n ^ 3 * ((12 * Kg n ^ 4 * intB n : ℝ) : ℂ) +
    rot n ^ 5 * ((8 * Kg n * intB n ^ 2 + 2 * Kg n ^ 2 * dFive n : ℝ) : ℂ) +
    rot n ^ 7 * (gSeven n : ℂ) := by
  have f := (cF_po h0 h1).integrable
  obtain ⟨i, v⟩ := int_four (cA_po h0 h1).integrable (cB_po h0 h1).integrable
    (cC_po h0 h1).integrable (cD_po h0 h1).integrable (rotI n ^ 3) (rotI n) (rot n) (rot n ^ 3)
  obtain ⟨j, w⟩ := int_four (cE_po h0 h1).integrable f f f (rot n ^ 5) (rot n ^ 7) 0 0
  have s := integral_add i j
  rw [v, w, int_cA h0 h1, int_cB h0 h1, int_cC h0 h1, int_cD h0 h1, int_cE h0 h1] at s
  have g : uSeven n = 2 * rot n * ∫ x in Ioi (0 : ℝ),
      ((Real.exp (-(2 * x)) * (0 + x) ^ n : ℝ) : ℂ) * threeZ n (0 + x) := rfl
  rw [g, ← integral_const_mul]
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_) (s.trans ?_)
  · have z := threeZ_real h0 h1 (mem_Ioi.mp hx).le
    show 2 * rot n * (((Real.exp (-(2 * x)) * (0 + x) ^ n : ℝ) : ℂ) * threeZ n (0 + x)) = _
    rw [zero_add, show Real.exp (-(2 * x)) = ex x from rfl]
    simp only [Complex.ofReal_mul] at z ⊢
    linear_combination (ex x : ℂ) * z
  · unfold gSeven
    ring

/-! ### The bound for g -/

/-- 2 ∫₀^t p b ≥ b². -/
theorem qq_ge (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) : Bg n t ^ 2 ≤ 2 * qq n t := by
  have b := b_po h0 h1
  have q := qq_po h0 h1
  have c : Po fun s => 2 * qq n s - Bg n s ^ 2 := by po
  have d : ∀ s, HasDerivAt (fun s => 2 * qq n s - Bg n s ^ 2) (4 * Bg n s ^ 2) s := fun s => by
    have b' := b_deriv h0 s
    have q' := qq_der h0 h1 s
    refine HasDerivAt.congr_deriv (by dr) ?_
    push_cast
    ring
  have m : MonotoneOn (fun s => 2 * qq n s - Bg n s ^ 2) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) c.1.continuousOn
      (fun s _ => (d s).differentiableAt.differentiableWithinAt) fun s _ => by
        rw [(d s).deriv]
        positivity
  have := m (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [qq_zero, b_zero] at this
  linarith

/-- R ≥ a b² / 2 + b³ / 6, where R = `lagg`. -/
theorem lagg_ge (h0 : 0 < n) (h1 : n < 1) {t : ℝ} (ht : 0 ≤ t) :
    av n t * Bg n t ^ 2 / 2 + Bg n t ^ 3 / 6 ≤ lagg n t := by
  have a := av_po h0 h1
  have b := b_po h0 h1
  have r := lagg_po h0 h1
  have c : Po fun s => lagg n s - 1 / 2 * (av n s * Bg n s ^ 2) - 1 / 6 * Bg n s ^ 3 := by po
  have d : ∀ s, HasDerivAt (fun s => Real.exp (2 * s) *
      (lagg n s - 1 / 2 * (av n s * Bg n s ^ 2) - 1 / 6 * Bg n s ^ 3))
      (Real.exp (2 * s) * (2 / 3 * Bg n s ^ 3)) s := fun s => by
    have a' := av_deriv h0 s
    have b' := b_deriv h0 s
    have r' := lagg_der h0 h1 s
    have e' := exp_deriv s
    refine HasDerivAt.congr_deriv (by dr) ?_
    unfold pab
    push_cast
    ring
  have m : MonotoneOn (fun s => Real.exp (2 * s) *
      (lagg n s - 1 / 2 * (av n s * Bg n s ^ 2) - 1 / 6 * Bg n s ^ 3)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (Continuous.mul (by fun_prop) c.1).continuousOn
      (fun s _ => (d s).differentiableAt.differentiableWithinAt) fun s hs => by
        rw [interior_Ici] at hs
        have b0 := B_nonneg h0 (mem_Ioi.mp hs).le
        rw [(d s).deriv]
        positivity
  have := m (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [lagg_zero, b_zero] at this
  have z := nonneg_of_mul_nonneg_right (le_trans (by norm_num) this) (Real.exp_pos (2 * t))
  linarith

/-- The inequality behind `gSeven_ge`: a sum of products of numbers ≥ 0. -/
theorem sum_nonneg {p a b K P r q : ℝ} (hb : 0 ≤ b) (hK : 0 ≤ K) (hv : 0 ≤ p / 2 - b)
    (hw : 0 ≤ a - p / 2) (hs : 0 ≤ a - K) (hQ : 0 ≤ 2 * q - b ^ 2)
    (hU : 0 ≤ 2 * P - a ^ 2 * b - a ^ 3) (hR : 0 ≤ r - a * b ^ 2 / 2 - b ^ 3 / 6) :
    0 ≤ p * (2 * (4 * a * r + 4 * P * b - 2 * a ^ 2 * b ^ 2) *
      (a ^ 2 - 2 * a * b + 2 * q - 5 / 2 * K ^ 2) + 16 * P * r + 16 * K ^ 2 * (P * b - a * b * q) +
      8 * (a ^ 3 * b * q + a ^ 2 * b * r - 2 * a * r * q) - 2 * K ^ 2 * (a ^ 3 * b - 2 * a * r)) := by
  obtain ⟨v, ev⟩ : ∃ v, v = p / 2 - b := ⟨_, rfl⟩
  obtain ⟨w, ew⟩ : ∃ w, w = a - p / 2 := ⟨_, rfl⟩
  obtain ⟨s, es⟩ : ∃ s, s = a - K := ⟨_, rfl⟩
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = 2 * q - b ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, eU⟩ : ∃ U, U = 2 * P - a ^ 2 * b - a ^ 3 := ⟨_, rfl⟩
  obtain ⟨R, eR⟩ : ∃ R, R = r - a * b ^ 2 / 2 - b ^ 3 / 6 := ⟨_, rfl⟩
  rw [← ev] at hv
  rw [← ew] at hw
  rw [← es] at hs
  rw [← eQ] at hQ
  rw [← eU] at hU
  rw [← eR] at hR
  have h : 0 ≤
      16 * v * U * R + 32 * v * s ^ 3 * R + 96 * v * K * s ^ 2 * R + 64 * v * K ^ 2 * s * R +
      16 * b * U * R + 32 * b * s ^ 3 * R + 96 * b * K * s ^ 2 * R + 64 * b * K ^ 2 * s * R +
      8 * b * v * Q * U + 6 * b * v * s ^ 2 * U + 16 * b * v * s ^ 3 * Q + 8 * b * v * s ^ 5 +
      12 * b * v * K * s * U + 48 * b * v * K * s ^ 2 * Q + 40 * b * v * K * s ^ 4 +
      2 * b * v * K ^ 2 * U + 32 * b * v * K ^ 2 * s * Q + 72 * b * v * K ^ 2 * s ^ 3 +
      56 * b * v * K ^ 3 * s ^ 2 + 16 * b * v * K ^ 4 * s + 2 * b * v * w * s * U +
      2 * b * v * w * K * U + 2 * b * v ^ 2 * w * U + 2 * b * v ^ 3 * U + 8 * b ^ 2 * Q * U +
      4 * b ^ 2 * s ^ 2 * U + 16 * b ^ 2 * s ^ 3 * Q + 8 * b ^ 2 * s ^ 5 + 8 * b ^ 2 * K * s * U +
      48 * b ^ 2 * K * s ^ 2 * Q + 40 * b ^ 2 * K * s ^ 4 + 32 * b ^ 2 * K ^ 2 * s * Q +
      72 * b ^ 2 * K ^ 2 * s ^ 3 + 56 * b ^ 2 * K ^ 3 * s ^ 2 + 16 * b ^ 2 * K ^ 4 * s +
      4 * b ^ 2 * w ^ 2 * U + 2 * b ^ 2 * v * w * U + 14 / 3 * b ^ 3 * v * U +
      64 / 3 * b ^ 3 * v * s ^ 3 + 64 * b ^ 3 * v * K * s ^ 2 + 128 / 3 * b ^ 3 * v * K ^ 2 * s +
      20 / 3 * b ^ 4 * U + 64 / 3 * b ^ 4 * s ^ 3 + 64 * b ^ 4 * K * s ^ 2 +
      128 / 3 * b ^ 4 * K ^ 2 * s := by positivity
  refine h.trans (le_of_eq ?_)
  rw [ev, ew, es, eQ, eU, eR]
  ring

/-- b ≤ p / 2. -/
theorem b_two (h0 : 0 < n) {t : ℝ} (ht : 0 ≤ t) : Bg n t ≤ t ^ n / 2 := by
  have i : IntervalIntegrable (fun y : ℝ => t ^ n / 2 * (2 * Real.exp (2 * y))) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f := fun y => t ^ n / 2 * Real.exp (2 * y)) (f' := fun y => t ^ n / 2 * (2 * Real.exp (2 * y)))
    (fun y _ => (exp_deriv y).const_mul _)
    i
  have m := intervalIntegral.integral_mono_on ht ((powI_cont h0).intervalIntegrable 0 t)
    i
    fun y hy => by
      have q := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.1 hy.2 h0.le) (Real.exp_pos (2 * y)).le
      linarith
  rw [v, mul_zero, Real.exp_zero] at m
  have k := mul_le_mul_of_nonneg_left m (ex_pos t).le
  have p0 := Real.rpow_nonneg ht n
  have x0 := mul_nonneg (ex_pos t).le p0
  have e : ex t * (t ^ n / 2 * Real.exp (2 * t) - t ^ n / 2 * 1) = t ^ n / 2 - ex t * t ^ n / 2 := by
    linear_combination (t ^ n / 2) * ex_mul_exp t
  rw [e] at k
  have f : Bg n t = ex t * ∫ y in (0 : ℝ)..t, Real.exp (2 * y) * y ^ n := rfl
  rw [f]
  linarith

/-- g ≥ 5/2 K² D. -/
theorem gSeven_ge (h0 : 0 < n) (h1 : n < 1) : 5 / 2 * (Kg n ^ 2 * dFive n) ≤ gSeven n := by
  have p := p_po h0 h1
  have a := av_po h0 h1
  have b := b_po h0 h1
  have x := Po.expo
  have l := lead_po h0 h1
  have r := lagg_po h0 h1
  have m := mid_po h0 h1
  have m2 := mTwo_po h0 h1
  have tt := tl_po h0 h1
  have ll := lg_po h0 h1
  have q := qq_po h0 h1
  have c := cThree_po h0 h1
  have f := cF_po h0 h1
  obtain ⟨g, eg⟩ : ∃ g : ℝ → ℝ, g = fun t =>
      16 * Kg n ^ 2 * (t ^ n * (lead n t * Bg n t - av n t * Bg n t * qq n t)) +
      8 * (t ^ n * (av n t ^ 3 * Bg n t * qq n t + av n t ^ 2 * Bg n t * lagg n t -
        2 * (av n t * lagg n t * qq n t))) -
      2 * Kg n ^ 2 * (t ^ n * (av n t ^ 3 * Bg n t - 2 * (av n t * lagg n t))) +
      2 * (t ^ n * av n t * lg n t) - av n t ^ 2 * cThree n t + 2 * (t ^ n * Bg n t * tl n t) -
      2 * (qq n t * cThree n t) := ⟨_, rfl⟩
  have gp : Po g := by
    rw [eg]
    po
  have h := ftc (g := g) (f := fun t => 16 * Kg n ^ 2 * (lead n t * qq n t) +
      8 * (av n t ^ 2 * lagg n t * qq n t) - 2 * Kg n ^ 2 * (av n t ^ 2 * lagg n t) -
      av n t ^ 2 * lg n t + 2 * (qq n t * tl n t))
    (d := fun t => g t + 2 * (16 * Kg n ^ 2 * (lead n t * qq n t) +
      8 * (av n t ^ 2 * lagg n t * qq n t) - 2 * Kg n ^ 2 * (av n t ^ 2 * lagg n t) -
      av n t ^ 2 * lg n t + 2 * (qq n t * tl n t))) (by po) gp (fun t => by
    have a' := av_deriv h0 t
    have b' := b_deriv h0 t
    have x' := ex_deriv t
    have l' := lead_der h0 h1 t
    have r' := lagg_der h0 h1 t
    have m' := mid_deriv h0 h1 t
    have m2' := mTwo_der h0 h1 t
    have tt' := tl_der h0 h1 t
    have ll' := lg_der h0 h1 t
    have q' := qq_der h0 h1 t
    refine HasDerivAt.congr_deriv (by dr) ?_
    rw [eg]
    unfold pab
    push_cast
    ring) (fun t => by ring)
  simp only [qq_zero, lagg_zero, lg_zero] at h
  have n0 : 0 ≤ ∫ t in Ioi (0 : ℝ),
      (ex t * cF n t + 5 / 2 * Kg n ^ 2 * (ex t * cThree n t) + ex t * g t) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have t0 := (mem_Ioi.mp ht).le
    have s := mul_nonneg (ex_pos t).le (sum_nonneg (p := t ^ n) (a := av n t) (b := Bg n t)
      (K := Kg n) (P := lead n t) (r := lagg n t) (q := qq n t) (B_nonneg h0 t0) (K_nonneg n)
      (by linarith [b_two h0 t0]) (by linarith [av_two h0 h1 t0]) (by linarith [av_ge h0 h1 t0])
      (by linarith [qq_ge h0 h1 t0]) (by linarith [lead_ge h0 h1 t0]) (by linarith [lagg_ge h0 h1 t0]))
    refine s.trans (le_of_eq ?_)
    rw [eg]
    unfold cF cThree
    ring
  have i1 : Integrable (fun t => ex t * cF n t) (volume.restrict (Ioi (0 : ℝ))) := f.integrable
  have i2 : Integrable (fun t => 5 / 2 * Kg n ^ 2 * (ex t * cThree n t)) (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.const_mul c.integrable _
  have i3 : Integrable (fun t => ex t * cF n t + 5 / 2 * Kg n ^ 2 * (ex t * cThree n t))
      (volume.restrict (Ioi (0 : ℝ))) := i1.add i2
  rw [integral_add i3 gp.integrable, integral_add i1 i2, integral_const_mul, h] at n0
  unfold gSeven dFive
  linarith

end

end FHTNum
