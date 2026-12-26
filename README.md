# FHT-Numerics

Lean 4 proofs that certain fixed numbers are not zero. The numbers come from the ladder theorem of
the [Floquet–Hadamard project](https://github.com/Sunseeker65/Floquet-Hadamard-Theorem), where they
are visible hypotheses. The aim of this repository is to prove them one after the other.

## What the first version states

| Module | Content |
| --- | --- |
| `FHTNumerics/Definitions.lean` | The functions A, B, C, the start values u₁, u₃, u₅, u₇ and the twenty numbers r. A, B, C, `pB`, `pC` and the phases are copied word for word from `FHT.lean`. |
| `FHTNumerics/Bounds.lean` | Integrability and elementary bounds. |
| `FHTNumerics/Signs.lean` | Signs of u₃ at n = 1/3 and of the form at n = 1/2; the comparison for n = 2/3. |
| `FHTNumerics/Series.lean` | `gi_box`: an integral lies between two finite rational sums. |
| `FHTNumerics/Values.lean` | Five values of the integral to six digits. |
| `FHTNumerics/DigitsTwenty.lean`, `DigitsFifty.lean` | The same method to twenty and fifty digits, to measure the cost. |
| `FHTNumerics/Chain.lean` | The chain that defines u₅ and u₇ starts with u₁ and u₃. |
| `FHTNumerics/Fifth.lean` | `uFive_form`: u₅ in closed form up to one bounded number, and the signs of u₅ at n = 1/5, 2/5, 3/5, 4/5, without numerics. |
| `FHTNumerics/Seventh.lean` | `uSeven_eq`: u₇ in closed form up to two bounded numbers. |
| `FHTNumerics/LastEight.lean` | The signs of u₇ at n = 1/7, …, 6/7 and the numbers r at n = 1/3 and 2/3, eighth powers. |
| `FHTNumerics/Results.lean` | `all_twenty`: none of the twenty numbers r is zero. |

## How it is checked

GitHub Actions builds every module with Lean 4.36.0 and Mathlib v4.36.0. `Audit.lean` then examines
the axioms of every constant. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
A gap, a warning or `native_decide` makes the run fail. The summary of each run shows the number of
theorems, which of the twenty numbers r are proved nonzero and, if it is red, where and why it failed.
`Report.lean` collects this and decides nothing.

A statement counts as proved only if the latest run on `main` is green.

## License

Apache License 2.0
