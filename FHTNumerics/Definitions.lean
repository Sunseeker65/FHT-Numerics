module

public import Mathlib

/-!
# Definitions

Everything the numerics is about. The functions `Ag`, `Bg`, `Kg`, `Cg`, `rot`, `rotI` are copied word
for word from the module `FHTN606RotatedModes` of `FHT.lean`, the functions `pB`, `pC` from
`FHTN608AbelIsU3`. A theorem proved here is therefore a theorem about the same objects there.

The exponent of the scale factor at the bang is n, 0 < n < 1. The path of integration is turned
onto the negative imaginary axis, s = −iτ, so that every integrand below is a real positive
function times a constant phase.

* `uOne`, `uThree`, `uFive`, `uSeven` are the start values of the calm state, orders 1, 3, 5, 7.
* `rFive…`, `rSeven…` are the coefficients of the power of the signal in the profile, the number
  r in the hypothesis `FHTN723Edge.Edge` of `FHTN726Exceptions`.
-/

@[expose] public section

namespace FHTNum
open Set MeasureTheory

/-! ### Copied from FHT.lean, N606 and N608 -/

/-- A(τ) = ∫₀^∞ e^(−2x) (τ + x)^n dx. -/
noncomputable def Ag (n τ : ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), Real.exp (-(2 * x)) * (τ + x) ^ n

/-- B(τ) = e^(−2τ) ∫₀^τ e^(2y) y^n dy. -/
noncomputable def Bg (n τ : ℝ) : ℝ :=
  Real.exp (-(2 * τ)) * ∫ y in (0 : ℝ)..τ, Real.exp (2 * y) * y ^ n

/-- K₀ = ∫₀^∞ e^(−2y) y^n dy. -/
noncomputable def Kg (n : ℝ) : ℝ := ∫ y in Ioi (0 : ℝ), Real.exp (-(2 * y)) * y ^ n

/-- C(τ) = e^(−2τ) K₀. -/
noncomputable def Cg (n τ : ℝ) : ℝ := Real.exp (-(2 * τ)) * Kg n

/-- e^(−iθ), θ = π n / 2. -/
noncomputable def rot (n : ℝ) : ℂ := Complex.exp (-((Real.pi * n / 2 : ℝ) : ℂ) * Complex.I)

/-- e^(iθ), θ = π n / 2. -/
noncomputable def rotI (n : ℝ) : ℂ := Complex.exp (((Real.pi * n / 2 : ℝ) : ℂ) * Complex.I)

/-- e^(−2τ) τ^n A(τ) B(τ). -/
noncomputable def pB (n τ : ℝ) : ℝ := Real.exp (-(2 * τ)) * τ ^ n * Ag n τ * Bg n τ

/-- e^(−2τ) τ^n A(τ) C(τ). -/
noncomputable def pC (n τ : ℝ) : ℝ := Real.exp (-(2 * τ)) * τ ^ n * Ag n τ * Cg n τ

/-! ### The start values of orders 1 and 3 -/

/-- I₁, the same as `intOne` (n = 2/3) and `intOne3` (n = 1/3) of N604 and N605. -/
noncomputable def intB (n : ℝ) : ℝ := ∫ τ in Ioi (0 : ℝ), pB n τ

/-- I₂, the same as `intTwo` (n = 2/3) and `intTwo3` (n = 1/3) of N604 and N605. -/
noncomputable def intC (n : ℝ) : ℝ := ∫ τ in Ioi (0 : ℝ), pC n τ

/-- u₁ = −2 e^(−iθ) K₀. -/
noncomputable def uOne (n : ℝ) : ℂ := -2 * rot n * ((Kg n : ℝ) : ℂ)

/-- u₃ = 4 (e^(−3iθ) I₁ + e^(−iθ) I₂), the limit in `FHTN608AbelIsU3.abel_split`. -/
noncomputable def uThree (n : ℝ) : ℂ :=
  4 * rot n ^ 3 * ((intB n : ℝ) : ℂ) + 4 * rot n * ((intC n : ℝ) : ℂ)

/-! ### The chain on the axis, for the orders 5 and 7

`waveOut` is the wave that comes in from the late vacuum, `waveIn` is the continuation of its
conjugate, `ax…Z` are the longitudinal parts, as in `FHTN555MassChain.cz_next`. -/

/-- 2 e^(−iθ) ∫₀^∞ e^(−2x) (τ + x)^n z(τ + x) dx. -/
noncomputable def waveOut (n : ℝ) (z : ℝ → ℂ) (τ : ℝ) : ℂ :=
  2 * rot n * ∫ x in Ioi (0 : ℝ), ((Real.exp (-(2 * x)) * (τ + x) ^ n : ℝ) : ℂ) * z (τ + x)

/-- e^(−2τ) (ū + 2 e^(−iθ) ∫₀^τ e^(2y) y^n z(y) dy). -/
noncomputable def waveIn (n : ℝ) (u : ℂ) (z : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ((Real.exp (-(2 * τ)) : ℝ) : ℂ) * (starRingEnd ℂ u +
    2 * rot n * ∫ y in (0 : ℝ)..τ, ((Real.exp (2 * y) * y ^ n : ℝ) : ℂ) * z y)

noncomputable def zeroZ : ℝ → ℂ := fun _ => -1
noncomputable def zeroW (n : ℝ) : ℝ → ℂ := waveOut n zeroZ
noncomputable def zeroS (n : ℝ) : ℝ → ℂ := waveIn n (zeroW n 0) zeroZ

noncomputable def oneZ (n : ℝ) : ℝ → ℂ := fun τ => zeroW n τ * zeroS n τ / 2
noncomputable def oneW (n : ℝ) : ℝ → ℂ := waveOut n (oneZ n)
noncomputable def oneS (n : ℝ) : ℝ → ℂ := waveIn n (oneW n 0) (oneZ n)

noncomputable def twoZ (n : ℝ) : ℝ → ℂ := fun τ =>
  (zeroW n τ * oneS n τ + oneW n τ * zeroS n τ + oneZ n τ ^ 2) / 2
noncomputable def twoW (n : ℝ) : ℝ → ℂ := waveOut n (twoZ n)
noncomputable def twoS (n : ℝ) : ℝ → ℂ := waveIn n (twoW n 0) (twoZ n)

noncomputable def threeZ (n : ℝ) : ℝ → ℂ := fun τ =>
  (zeroW n τ * twoS n τ + oneW n τ * oneS n τ + twoW n τ * zeroS n τ) / 2 + oneZ n τ * twoZ n τ

/-- u₅, the start value of order 5. -/
noncomputable def uFive (n : ℝ) : ℂ := twoW n 0

/-- u₇, the start value of order 7. -/
noncomputable def uSeven (n : ℝ) : ℂ := waveOut n (threeZ n) 0

/-! ### The twenty numbers r

The rational factors come from the expansion of the profile at the bang (exact computation). -/

/-- |u₁|⁴ + 8 Re (u₁ ū₃). -/
noncomputable def halfForm (n : ℝ) : ℝ :=
  ((uOne n).re ^ 2 + (uOne n).im ^ 2) ^ 2 +
    8 * ((uOne n).re * (uThree n).re + (uOne n).im * (uThree n).im)

/-- |u₁|⁶ + 8 |u₁|² Re (u₁ ū₃) + 16 Re (u₁ ū₅) + 8 |u₃|², divided by 8. -/
noncomputable def thirdForm (n : ℝ) : ℝ :=
  ((uOne n).re ^ 2 + (uOne n).im ^ 2) ^ 3 / 8 +
    ((uOne n).re ^ 2 + (uOne n).im ^ 2) *
      ((uOne n).re * (uThree n).re + (uOne n).im * (uThree n).im) +
    2 * ((uOne n).re * (uFive n).re + (uOne n).im * (uFive n).im) +
    ((uThree n).re ^ 2 + (uThree n).im ^ 2)

/-! Sixth powers of the masses, p = 5. -/
noncomputable def rFiveFifth1 : ℝ := 4 / 3 * (uFive (1 / 5)).im
noncomputable def rFiveFifth2 : ℝ := 2 / 3 * (uFive (2 / 5)).re
noncomputable def rFiveFifth3 : ℝ := -(4 / 15) * (uFive (3 / 5)).im
noncomputable def rFiveFifth4 : ℝ := -(4 / 45) * (uFive (4 / 5)).re
noncomputable def rFiveHalf : ℝ := -(32 / 945) * halfForm (1 / 2)
noncomputable def rFiveThird1 : ℝ := 27 / 44 * (uThree (1 / 3)).im
noncomputable def rFiveThird2 : ℝ := 27 / 104 * (uThree (2 / 3)).re

/-! Eighth powers of the masses, p = 7. -/
noncomputable def rSevenSeventh1 : ℝ := -(4 / 15) * (uSeven (1 / 7)).im
noncomputable def rSevenSeventh2 : ℝ := -(4 / 45) * (uSeven (2 / 7)).re
noncomputable def rSevenSeventh3 : ℝ := 8 / 315 * (uSeven (3 / 7)).im
noncomputable def rSevenSeventh4 : ℝ := 2 / 315 * (uSeven (4 / 7)).re
noncomputable def rSevenSeventh5 : ℝ := -(4 / 2835) * (uSeven (5 / 7)).im
noncomputable def rSevenSeventh6 : ℝ := -(4 / 14175) * (uSeven (6 / 7)).re
noncomputable def rSevenFifth1 : ℝ := -(2875 / 8262) * (uFive (1 / 5)).im
noncomputable def rSevenFifth2 : ℝ := -(5375 / 54549) * (uFive (2 / 5)).re
noncomputable def rSevenFifth3 : ℝ := 164875 / 5765256 * (uFive (3 / 5)).im
noncomputable def rSevenFifth4 : ℝ := 9988025 / 1468077534 * (uFive (4 / 5)).re
noncomputable def rSevenHalf : ℝ := 120832 / 30405375 * halfForm (1 / 2)
noncomputable def rSevenThird1 : ℝ :=
  729 / 34580 * thirdForm (1 / 3) - 81 / 1216 * (uThree (1 / 3)).im
noncomputable def rSevenThird2 : ℝ :=
  -(6561 / 9784775) * thirdForm (2 / 3) - 54 / 3887 * (uThree (2 / 3)).re

end FHTNum
