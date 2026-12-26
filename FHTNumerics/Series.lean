import FHTNumerics.Bounds

/-!
# From an integral to a finite computation

`gi_box` is the general theorem behind all numbers: for natural numbers c ≥ 2, k, b ≥ 1, v ≥ 1 the
integral G(c, k/b) = ∫₀^∞ e^(−c y) y^(k/b) dy lies between two rational numbers that are finite sums.
The cut is at T = v^b, so that T^(k/b) = v^k is a whole number and no root is left. Up to T the
exponential is replaced by its Taylor sum with M terms, the error is the size of the next term.
Beyond T the integral is at most v^k e^(−c T), and e > 27/10.

A single number is then one `decide +kernel` about rational numbers. No further axiom enters.
-/

namespace FHTNum
open Set MeasureTheory
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-! ### The computation, in rational numbers -/

/-- The m-th term, (c T)^m / m! · v^k T · b / (k + b (m+1)) with T = v^b. -/
def qterm (c v k b m : ℕ) : ℚ :=
  (((c * v ^ b) ^ m * b * v ^ (k + b) : ℕ) : ℚ) / ((m.factorial * (k + b * (m + 1)) : ℕ) : ℚ)

/-- The alternating sum of the first m terms. -/
def qsum (c v k b : ℕ) : ℕ → ℚ
  | 0 => 0
  | m + 1 => if m % 2 = 0 then qsum c v k b m + qterm c v k b m else qsum c v k b m - qterm c v k b m

/-- The bound v^k (10/27)^(c T) for the part beyond T. -/
def qtail (c v k b : ℕ) : ℚ :=
  ((v ^ k * 10 ^ (c * v ^ b) : ℕ) : ℚ) / ((27 ^ (c * v ^ b) : ℕ) : ℚ)

/-! ### The Taylor sum of e^(−x) -/

/-- Sum of the first M terms of e^(−x). -/
noncomputable def pe : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, x => pe m x + (-1) ^ m / (m.factorial : ℝ) * x ^ m

theorem pe_succ (m : ℕ) (x : ℝ) : pe (m + 1) x = pe m x + (-1) ^ m / (m.factorial : ℝ) * x ^ m :=
  rfl

theorem pe_cont : ∀ m : ℕ, Continuous (pe m)
  | 0 => continuous_const
  | m + 1 => (pe_cont m).add (by fun_prop :
      Continuous fun x : ℝ => (-1) ^ m / (m.factorial : ℝ) * x ^ m)

theorem pe_zero (m : ℕ) : pe (m + 1) 0 = 1 := by
  induction m with
  | zero =>
    rw [pe_succ]
    simp [pe]
  | succ m ih =>
    rw [pe_succ, ih, zero_pow (Nat.succ_ne_zero m), mul_zero, add_zero]

theorem deriv_alg_one {p F : ℝ} (hp : p ≠ 0) (hF : F ≠ 0) (X : ℝ) :
    1 / (p * F) * (p * X) = 1 / F * X := by
  first
    | (field_simp; done)
    | (field_simp; ring1)

theorem deriv_alg {p F : ℝ} (hp : p ≠ 0) (hF : F ≠ 0) (a X : ℝ) {m : ℕ} :
    a ^ (m + 1) / (p * F) * (p * X) = a * (a ^ m / F * X) := by
  have h := deriv_alg_one hp hF X
  calc a ^ (m + 1) / (p * F) * (p * X) = a * a ^ m * (1 / (p * F) * (p * X)) := by ring
    _ = a * a ^ m * (1 / F * X) := by rw [h]
    _ = a * (a ^ m / F * X) := by ring

/-- The derivative of the (m+1)-st term is minus the m-th term. -/
theorem term_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (-1) ^ (m + 1) / ((m + 1).factorial : ℝ) * y ^ (m + 1))
      (-((-1) ^ m / (m.factorial : ℝ) * x ^ m)) x := by
  have h : HasDerivAt (fun y : ℝ => (-1) ^ (m + 1) / ((m + 1).factorial : ℝ) * y ^ (m + 1))
      ((-1) ^ (m + 1) / ((m + 1).factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * x ^ m)) x :=
    HasDerivAt.const_mul _ (hasDerivAt_pow (m + 1) x)
  refine h.congr_deriv ?_
  have f0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have m0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  rw [Nat.factorial_succ, Nat.cast_mul]
  rw [deriv_alg m0 f0 (-1) (x ^ m)]
  exact neg_one_mul _

theorem pe_deriv (m : ℕ) (x : ℝ) : HasDerivAt (pe (m + 1)) (-pe m x) x := by
  induction m with
  | zero =>
    have e : pe (0 + 1) = fun _ : ℝ => (1 : ℝ) := by
      funext y
      rw [pe_succ]
      simp [pe]
    have z : -pe 0 x = 0 := neg_zero
    rw [e, z]
    exact hasDerivAt_const x 1
  | succ m ih =>
    have h : HasDerivAt (fun y : ℝ => pe (m + 1) y +
        (-1) ^ (m + 1) / ((m + 1).factorial : ℝ) * y ^ (m + 1))
        (-pe m x + -((-1) ^ m / (m.factorial : ℝ) * x ^ m)) x :=
      HasDerivAt.fun_add ih (term_deriv m x)
    have e : -pe (m + 1) x = -pe m x + -((-1) ^ m / (m.factorial : ℝ) * x ^ m) := by
      rw [pe_succ]
      ring
    rw [e]
    exact h

theorem bound_deriv (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 / ((m + 1).factorial : ℝ) * y ^ (m + 1))
      (1 / (m.factorial : ℝ) * x ^ m) x := by
  have h : HasDerivAt (fun y : ℝ => 1 / ((m + 1).factorial : ℝ) * y ^ (m + 1))
      (1 / ((m + 1).factorial : ℝ) * (((m + 1 : ℕ) : ℝ) * x ^ m)) x :=
    HasDerivAt.const_mul _ (hasDerivAt_pow (m + 1) x)
  refine h.congr_deriv ?_
  have m0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
  have f0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  rw [Nat.factorial_succ, Nat.cast_mul]
  exact deriv_alg_one m0 f0 (x ^ m)

theorem exp_neg_deriv (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
  have h : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    HasDerivAt.exp (hasDerivAt_neg x)
  exact h.congr_deriv (by ring)

/-- |e^(−x) − (first m terms)| ≤ x^m / m! for x ≥ 0. -/
theorem exp_taylor : ∀ (m : ℕ) (x : ℝ), 0 ≤ x →
    ‖Real.exp (-x) - pe m x‖ ≤ 1 / (m.factorial : ℝ) * x ^ m := by
  intro m
  induction m with
  | zero =>
    intro x hx
    have e : Real.exp (-x) - pe 0 x = Real.exp (-x) := sub_zero _
    rw [e, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_zero]
    exact h
  | succ m ih =>
    intro x hx
    have c : ContinuousOn (fun y : ℝ => Real.exp (-y) - pe (m + 1) y) (Icc 0 x) :=
      ((by fun_prop : Continuous fun y : ℝ => Real.exp (-y)).sub (pe_cont (m + 1))).continuousOn
    have d : ∀ y ∈ Ico (0 : ℝ) x, HasDerivWithinAt (fun y : ℝ => Real.exp (-y) - pe (m + 1) y)
        (-(Real.exp (-y) - pe m y)) (Ici y) y := by
      intro y _
      have h : HasDerivAt (fun y : ℝ => Real.exp (-y) - pe (m + 1) y)
          (-Real.exp (-y) - -pe m y) y := HasDerivAt.fun_sub (exp_neg_deriv y) (pe_deriv m y)
      have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y) - pe (m + 1) y)
          (-(Real.exp (-y) - pe m y)) y := h.congr_deriv (by ring)
      exact h2.hasDerivWithinAt
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun y : ℝ => Real.exp (-y) - pe (m + 1) y) (a := 0) (b := x) c d
      (B := fun y : ℝ => 1 / ((m + 1).factorial : ℝ) * y ^ (m + 1))
      (B' := fun y : ℝ => 1 / (m.factorial : ℝ) * y ^ m) ?_ (bound_deriv m) ?_ ⟨hx, le_rfl⟩
    · show ‖Real.exp (-0) - pe (m + 1) 0‖ ≤ 1 / ((m + 1).factorial : ℝ) * 0 ^ (m + 1)
      refine le_of_eq ?_
      rw [pe_zero, neg_zero, Real.exp_zero, sub_self, norm_zero, zero_pow (Nat.succ_ne_zero m),
        mul_zero]
    · intro y hy
      show ‖-(Real.exp (-y) - pe m y)‖ ≤ 1 / (m.factorial : ℝ) * y ^ m
      rw [norm_neg]
      exact ih y hy.1

/-! ### Powers of the cut T = v^b -/

theorem pow_cut (v k m : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ((v : ℝ) ^ b) ^ ((m : ℝ) + (k : ℝ) / b + 1) = ((v : ℝ) ^ b) ^ m * (v : ℝ) ^ (k + b) := by
  have b0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have q : (k : ℝ) / b * b = k := div_mul_cancel₀ _ b0
  have e : (b : ℝ) * ((m : ℝ) + (k : ℝ) / b + 1) = ((b * m + (k + b) : ℕ) : ℝ) := by
    push_cast
    linear_combination q
  calc ((v : ℝ) ^ b) ^ ((m : ℝ) + (k : ℝ) / b + 1)
      = ((v : ℝ) ^ (b : ℝ)) ^ ((m : ℝ) + (k : ℝ) / b + 1) := by rw [Real.rpow_natCast]
    _ = (v : ℝ) ^ ((b : ℝ) * ((m : ℝ) + (k : ℝ) / b + 1)) :=
        (Real.rpow_mul (Nat.cast_nonneg v) _ _).symm
    _ = (v : ℝ) ^ ((b * m + (k + b) : ℕ) : ℝ) := by rw [e]
    _ = (v : ℝ) ^ (b * m + (k + b)) := Real.rpow_natCast _ _
    _ = ((v : ℝ) ^ b) ^ m * (v : ℝ) ^ (k + b) := by rw [pow_add, pow_mul]

theorem pow_cut_zero (v k : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    ((v : ℝ) ^ b) ^ ((k : ℝ) / b) = (v : ℝ) ^ k := by
  have b0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : (b : ℝ) * ((k : ℝ) / b) = (k : ℝ) := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ b0
  calc ((v : ℝ) ^ b) ^ ((k : ℝ) / b)
      = ((v : ℝ) ^ (b : ℝ)) ^ ((k : ℝ) / b) := by rw [Real.rpow_natCast]
    _ = (v : ℝ) ^ ((b : ℝ) * ((k : ℝ) / b)) := (Real.rpow_mul (Nat.cast_nonneg v) _ _).symm
    _ = (v : ℝ) ^ (k : ℝ) := by rw [e]
    _ = (v : ℝ) ^ k := Real.rpow_natCast _ _

/-! ### The part up to T -/

/-- ∫₀^T y^m y^(k/b) dy. -/
theorem base_int (v k m : ℕ) {b : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) :
    ∫ y in (0 : ℝ)..(v : ℝ) ^ b, y ^ m * y ^ ((k : ℝ) / b) =
      ((v : ℝ) ^ b) ^ m * (v : ℝ) ^ (k + b) * b / ((k : ℝ) + b * ((m : ℝ) + 1)) := by
  have b1 : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have k1 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have a0 : 0 < (k : ℝ) / b := div_pos k1 b1
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have T0 : (0 : ℝ) ≤ (v : ℝ) ^ b := pow_nonneg (Nat.cast_nonneg v) b
  have q : (k : ℝ) / b * b = k := div_mul_cancel₀ _ b1.ne'
  have n1 : (-1 : ℝ) < (m : ℝ) + (k : ℝ) / b := by linarith
  have n2 : (m : ℝ) + (k : ℝ) / b + 1 ≠ 0 := by
    have h : 0 < (m : ℝ) + (k : ℝ) / b + 1 := by linarith
    exact h.ne'
  have n3 : (m : ℝ) + (k : ℝ) / b ≠ 0 := by
    have h : 0 < (m : ℝ) + (k : ℝ) / b := by linarith
    exact h.ne'
  have e : ∫ y in (0 : ℝ)..(v : ℝ) ^ b, y ^ m * y ^ ((k : ℝ) / b) =
      ∫ y in (0 : ℝ)..(v : ℝ) ^ b, y ^ ((m : ℝ) + (k : ℝ) / b) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le T0] at hy
    show y ^ m * y ^ ((k : ℝ) / b) = y ^ ((m : ℝ) + (k : ℝ) / b)
    rw [Real.rpow_add' hy.1 n3, Real.rpow_natCast]
  have d : (m : ℝ) + (k : ℝ) / b + 1 = ((k : ℝ) + b * ((m : ℝ) + 1)) / b := by
    rw [eq_div_iff b1.ne']
    linear_combination q
  rw [e, integral_rpow (Or.inl n1), Real.zero_rpow n2, sub_zero,
    pow_cut v k m hb, d, div_div_eq_mul_div]

/-- The m-th term as a real number. -/
noncomputable def rterm (c v k b m : ℕ) : ℝ :=
  ((c : ℝ) * (v : ℝ) ^ b) ^ m * b * (v : ℝ) ^ (k + b) /
    ((m.factorial : ℝ) * ((k : ℝ) + b * ((m : ℝ) + 1)))

theorem qterm_cast (c v k b m : ℕ) : ((qterm c v k b m : ℚ) : ℝ) = rterm c v k b m := by
  unfold qterm rterm
  push_cast
  first
    | done
    | rfl

theorem term_alg (m : ℕ) (e C V W B F D : ℝ) :
    e / F * C ^ m * (V ^ m * W * B / D) = e * ((C * V) ^ m * B * W / (F * D)) := by
  rw [mul_pow]
  ring

theorem rpow_c (k b : ℕ) : Continuous fun y : ℝ => y ^ ((k : ℝ) / b) :=
  Real.continuous_rpow_const (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg b))

/-- One term of the Taylor sum, integrated. -/
theorem term_int (c v k m : ℕ) (e : ℝ) {b : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) :
    ∫ y in (0 : ℝ)..(v : ℝ) ^ b, e / (m.factorial : ℝ) * ((c : ℝ) * y) ^ m * y ^ ((k : ℝ) / b) =
      e * rterm c v k b m := by
  have f : (fun y : ℝ => e / (m.factorial : ℝ) * ((c : ℝ) * y) ^ m * y ^ ((k : ℝ) / b)) =
      fun y : ℝ => e / (m.factorial : ℝ) * (c : ℝ) ^ m * (y ^ m * y ^ ((k : ℝ) / b)) := by
    funext y
    rw [mul_pow]
    ring
  rw [f, intervalIntegral.integral_const_mul, base_int v k m hb hk]
  exact term_alg m e c ((v : ℝ) ^ b) ((v : ℝ) ^ (k + b)) b (m.factorial : ℝ)
    ((k : ℝ) + b * ((m : ℝ) + 1))

theorem qsum_succ (c v k b m : ℕ) :
    qsum c v k b (m + 1) = qsum c v k b m + (-1) ^ m * qterm c v k b m := by
  have d : qsum c v k b (m + 1) = if m % 2 = 0 then qsum c v k b m + qterm c v k b m
      else qsum c v k b m - qterm c v k b m := rfl
  rcases Nat.even_or_odd m with h | h
  · have e : m % 2 = 0 := Nat.even_iff.1 h
    rw [d, h.neg_one_pow, one_mul]
    simp [e]
  · have e : m % 2 = 1 := Nat.odd_iff.1 h
    rw [d, h.neg_one_pow, neg_one_mul]
    simp [e, sub_eq_add_neg]

/-- The Taylor sum, integrated up to T, is the rational sum. -/
theorem sum_int (c v k : ℕ) {b : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) (m : ℕ) :
    ∫ y in (0 : ℝ)..(v : ℝ) ^ b, pe m ((c : ℝ) * y) * y ^ ((k : ℝ) / b) =
      ((qsum c v k b m : ℚ) : ℝ) := by
  induction m with
  | zero =>
    have f : (fun y : ℝ => pe 0 ((c : ℝ) * y) * y ^ ((k : ℝ) / b)) = fun _ => (0 : ℝ) := by
      funext y
      exact zero_mul _
    have z : qsum c v k b 0 = 0 := rfl
    rw [f, z, intervalIntegral.integral_zero, Rat.cast_zero]
  | succ m ih =>
    have f : (fun y : ℝ => pe (m + 1) ((c : ℝ) * y) * y ^ ((k : ℝ) / b)) =
        fun y : ℝ => pe m ((c : ℝ) * y) * y ^ ((k : ℝ) / b) +
          (-1) ^ m / (m.factorial : ℝ) * ((c : ℝ) * y) ^ m * y ^ ((k : ℝ) / b) := by
      funext y
      rw [pe_succ, add_mul]
    have c1 : Continuous fun y : ℝ => pe m ((c : ℝ) * y) * y ^ ((k : ℝ) / b) :=
      ((pe_cont m).comp (by fun_prop : Continuous fun y : ℝ => (c : ℝ) * y)).mul (rpow_c k b)
    have c2 : Continuous fun y : ℝ =>
        (-1) ^ m / (m.factorial : ℝ) * ((c : ℝ) * y) ^ m * y ^ ((k : ℝ) / b) :=
      (by fun_prop : Continuous fun y : ℝ =>
        (-1) ^ m / (m.factorial : ℝ) * ((c : ℝ) * y) ^ m).mul (rpow_c k b)
    have j1 : IntervalIntegrable (fun y : ℝ => pe m ((c : ℝ) * y) * y ^ ((k : ℝ) / b)) volume 0
        ((v : ℝ) ^ b) := c1.intervalIntegrable 0 _
    have j2 : IntervalIntegrable (fun y : ℝ =>
        (-1) ^ m / (m.factorial : ℝ) * ((c : ℝ) * y) ^ m * y ^ ((k : ℝ) / b)) volume 0
        ((v : ℝ) ^ b) := c2.intervalIntegrable 0 _
    rw [f, intervalIntegral.integral_add j1 j2,
      ih, term_int c v k m _ hb hk, qsum_succ, Rat.cast_add, Rat.cast_mul, qterm_cast]
    push_cast
    first
      | done
      | rfl

theorem full_c (c k b : ℕ) :
    Continuous fun y : ℝ => Real.exp (-((c : ℝ) * y)) * y ^ ((k : ℝ) / b) :=
  (by fun_prop : Continuous fun y : ℝ => Real.exp (-((c : ℝ) * y))).mul (rpow_c k b)

/-- Up to T the error is at most the next term. -/
theorem head (c v k : ℕ) {b : ℕ} (hb : 1 ≤ b) (hk : 1 ≤ k) (m : ℕ) :
    ‖(∫ y in (0 : ℝ)..(v : ℝ) ^ b, Real.exp (-((c : ℝ) * y)) * y ^ ((k : ℝ) / b)) -
      ((qsum c v k b m : ℚ) : ℝ)‖ ≤ ((qterm c v k b m : ℚ) : ℝ) := by
  have T0 : (0 : ℝ) ≤ (v : ℝ) ^ b := pow_nonneg (Nat.cast_nonneg v) b
  have c1 : Continuous fun y : ℝ => pe m ((c : ℝ) * y) * y ^ ((k : ℝ) / b) :=
    ((pe_cont m).comp (by fun_prop : Continuous fun y : ℝ => (c : ℝ) * y)).mul (rpow_c k b)
  have c2 : Continuous fun y : ℝ =>
      1 / (m.factorial : ℝ) * ((c : ℝ) * y) ^ m * y ^ ((k : ℝ) / b) :=
    (by fun_prop : Continuous fun y : ℝ =>
      1 / (m.factorial : ℝ) * ((c : ℝ) * y) ^ m).mul (rpow_c k b)
  have t := term_int c v k m 1 hb hk
  rw [one_mul, ← qterm_cast] at t
  have j0 : IntervalIntegrable (fun y : ℝ => Real.exp (-((c : ℝ) * y)) * y ^ ((k : ℝ) / b)) volume 0
      ((v : ℝ) ^ b) := (full_c c k b).intervalIntegrable 0 _
  have j1 : IntervalIntegrable (fun y : ℝ => pe m ((c : ℝ) * y) * y ^ ((k : ℝ) / b)) volume 0
      ((v : ℝ) ^ b) := c1.intervalIntegrable 0 _
  have j2 : IntervalIntegrable (fun y : ℝ =>
      1 / (m.factorial : ℝ) * ((c : ℝ) * y) ^ m * y ^ ((k : ℝ) / b)) volume 0
      ((v : ℝ) ^ b) := c2.intervalIntegrable 0 _
  rw [← sum_int c v k hb hk m, ← t, ← intervalIntegral.integral_sub j0 j1]
  refine intervalIntegral.norm_integral_le_of_norm_le T0 (ae_of_all _ fun y hy => ?_) j2
  have y0 : 0 ≤ y := hy.1.le
  have r0 := Real.rpow_nonneg y0 ((k : ℝ) / b)
  have h := exp_taylor m ((c : ℝ) * y) (mul_nonneg (Nat.cast_nonneg c) y0)
  show ‖Real.exp (-((c : ℝ) * y)) * y ^ ((k : ℝ) / b) -
      pe m ((c : ℝ) * y) * y ^ ((k : ℝ) / b)‖ ≤
      1 / (m.factorial : ℝ) * ((c : ℝ) * y) ^ m * y ^ ((k : ℝ) / b)
  rw [← sub_mul, norm_mul, Real.norm_of_nonneg r0]
  exact mul_le_mul_of_nonneg_right h r0

/-! ### The part beyond T -/

/-- y^a ≤ T^a e^(y−T) for y ≥ T ≥ a. -/
theorem far_point {a T y : ℝ} (ha : 0 ≤ a) (hT : 0 < T) (haT : a ≤ T) (hy : T ≤ y) :
    y ^ a ≤ T ^ a * Real.exp (y - T) := by
  have q0 : 0 ≤ y / T := div_nonneg (hT.le.trans hy) hT.le
  have q1 : 1 ≤ y / T := (one_le_div hT).2 hy
  have e1 : y / T ≤ Real.exp (y / T - 1) := by
    have h := Real.add_one_le_exp (y / T - 1)
    linarith
  have e2 : (y / T) ^ a ≤ Real.exp ((y / T - 1) * a) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow q0 e1 ha
  have e3 : (y / T - 1) * a ≤ y - T := by
    have m := mul_le_mul_of_nonneg_left haT (by linarith : 0 ≤ y / T - 1)
    have d : (y / T - 1) * T = y - T := by rw [sub_mul, div_mul_cancel₀ _ hT.ne', one_mul]
    rw [d] at m
    exact m
  have e4 : y ^ a = T ^ a * (y / T) ^ a := by
    rw [← Real.mul_rpow hT.le q0]
    congr 1
    rw [mul_comm]
    exact (div_mul_cancel₀ _ hT.ne').symm
  rw [e4]
  exact mul_le_mul_of_nonneg_left (e2.trans (Real.exp_le_exp.2 e3)) (Real.rpow_nonneg hT.le _)

theorem tail_le {c a T : ℝ} (hc : 2 ≤ c) (ha : 0 ≤ a) (hT : 0 < T) (haT : a ≤ T) :
    ∫ y in Ioi T, Real.exp (-(c * y)) * y ^ a ≤ T ^ a * Real.exp (-(c * T)) := by
  have i1 : IntegrableOn (fun y : ℝ => Real.exp (-(c * y)) * y ^ a) (Ioi T) :=
    (gi_int (by linarith) ha).mono_set (Ioi_subset_Ioi hT.le)
  have i2 : IntegrableOn (fun y : ℝ => T ^ a * Real.exp (-((c - 1) * T)) * Real.exp (-y)) (Ioi T) :=
    Integrable.const_mul (integrableOn_exp_neg_Ioi T) _
  have h : ∫ y in Ioi T, Real.exp (-(c * y)) * y ^ a ≤
      ∫ y in Ioi T, T ^ a * Real.exp (-((c - 1) * T)) * Real.exp (-y) := by
    refine setIntegral_mono_on i1 i2 measurableSet_Ioi fun y hy => ?_
    have yT : T ≤ y := (mem_Ioi.mp hy).le
    have p := mul_le_mul_of_nonneg_left (far_point ha hT haT yT) (Real.exp_pos (-(c * y))).le
    have m := mul_le_mul_of_nonneg_left yT (by linarith : 0 ≤ c - 2)
    have x : Real.exp (-(c * y)) * Real.exp (y - T) ≤
        Real.exp (-((c - 1) * T)) * Real.exp (-y) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have s := mul_le_mul_of_nonneg_left x (Real.rpow_nonneg hT.le a)
    show Real.exp (-(c * y)) * y ^ a ≤ T ^ a * Real.exp (-((c - 1) * T)) * Real.exp (-y)
    linarith
  rw [integral_const_mul, integral_exp_neg_Ioi, mul_assoc, ← Real.exp_add,
    show -((c - 1) * T) + -T = -(c * T) by ring] at h
  exact h

theorem exp_nat_le (N : ℕ) : Real.exp (-(N : ℝ)) ≤ ((10 : ℝ) / 27) ^ N := by
  have e : Real.exp (-(N : ℝ)) = Real.exp (-1) ^ N := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have g : (27 : ℝ) / 10 ≤ Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have i : Real.exp (-1) ≤ (10 : ℝ) / 27 := by
    rw [Real.exp_neg]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 27 / 10) g
    rw [inv_div] at h
    exact h
  rw [e]
  exact pow_le_pow_left₀ (Real.exp_pos _).le i N

theorem qtail_cast (c v k b : ℕ) :
    ((qtail c v k b : ℚ) : ℝ) = (v : ℝ) ^ k * ((10 : ℝ) / 27) ^ (c * v ^ b) := by
  unfold qtail
  push_cast
  rw [div_pow, mul_div_assoc]

/-! ### The theorem -/

/-- G(c, k/b) lies between the two rational sums. -/
theorem gi_encl {c v k b : ℕ} (m : ℕ) (hc : 2 ≤ c) (hv : 1 ≤ v) (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hT : k ≤ b * v ^ b) :
    ((qsum c v k b m : ℚ) : ℝ) - ((qterm c v k b m : ℚ) : ℝ) ≤ Gi c ((k : ℝ) / b) ∧
      Gi c ((k : ℝ) / b) ≤ ((qsum c v k b m : ℚ) : ℝ) + ((qterm c v k b m : ℚ) : ℝ) +
        ((qtail c v k b : ℚ) : ℝ) := by
  have c2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have b1 : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have a0 : 0 ≤ (k : ℝ) / b := div_nonneg (Nat.cast_nonneg k) b1.le
  have v1 : (0 : ℝ) < v := Nat.cast_pos.2 (by omega)
  have T0 : (0 : ℝ) < (v : ℝ) ^ b := pow_pos v1 b
  have aT : (k : ℝ) / b ≤ (v : ℝ) ^ b := by
    rw [div_le_iff₀ b1, mul_comm]
    exact_mod_cast hT
  have i0 : IntegrableOn (fun y : ℝ => Real.exp (-((c : ℝ) * y)) * y ^ ((k : ℝ) / b)) (Ioi 0) :=
    gi_int (by linarith) a0
  have s : (∫ y in (0 : ℝ)..(v : ℝ) ^ b, Real.exp (-((c : ℝ) * y)) * y ^ ((k : ℝ) / b)) +
      (∫ y in Ioi ((v : ℝ) ^ b), Real.exp (-((c : ℝ) * y)) * y ^ ((k : ℝ) / b)) =
      Gi c ((k : ℝ) / b) :=
    intervalIntegral.integral_interval_add_Ioi i0 (i0.mono_set (Ioi_subset_Ioi T0.le))
  have t0 : 0 ≤ ∫ y in Ioi ((v : ℝ) ^ b), Real.exp (-((c : ℝ) * y)) * y ^ ((k : ℝ) / b) :=
    setIntegral_nonneg measurableSet_Ioi fun y hy =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (T0.le.trans (mem_Ioi.mp hy).le) _)
  have t1 : ∫ y in Ioi ((v : ℝ) ^ b), Real.exp (-((c : ℝ) * y)) * y ^ ((k : ℝ) / b) ≤
      ((qtail c v k b : ℚ) : ℝ) := by
    refine (tail_le c2 a0 T0 aT).trans ?_
    rw [pow_cut_zero v k hb, qtail_cast]
    have e := exp_nat_le (c * v ^ b)
    push_cast at e
    exact mul_le_mul_of_nonneg_left e (pow_nonneg v1.le k)
  have h := head c v k hb hk m
  rw [Real.norm_eq_abs, abs_le] at h
  constructor
  · linarith [h.1]
  · linarith [h.2]

/-- The form in which it is used: two checks between rational numbers give an enclosure. -/
theorem gi_box {c v k b : ℕ} (m : ℕ) (lo hi : ℚ) (hc : 2 ≤ c) (hv : 1 ≤ v) (hb : 1 ≤ b)
    (hk : 1 ≤ k) (hT : k ≤ b * v ^ b) (h1 : lo ≤ qsum c v k b m - qterm c v k b m)
    (h2 : qsum c v k b m + qterm c v k b m + qtail c v k b ≤ hi) :
    (lo : ℝ) ≤ Gi c ((k : ℝ) / b) ∧ Gi c ((k : ℝ) / b) ≤ (hi : ℝ) := by
  have e := gi_encl m hc hv hb hk hT
  have r1 : (lo : ℝ) ≤ ((qsum c v k b m - qterm c v k b m : ℚ) : ℝ) := Rat.cast_le.2 h1
  have r2 : ((qsum c v k b m + qterm c v k b m + qtail c v k b : ℚ) : ℝ) ≤ (hi : ℝ) :=
    Rat.cast_le.2 h2
  rw [Rat.cast_sub] at r1
  rw [Rat.cast_add, Rat.cast_add] at r2
  exact ⟨r1.trans e.1, e.2.trans r2⟩

end FHTNum
