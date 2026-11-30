-- Prove2me | solution 1 for WignerSemicircle.semicircleMoment_four
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T06:59:40.355556+00:00
-- url     : https://prove2.me/submissions/c0530226-2691-4242-8301-3538b70ed334

-- Sol generated from Probability/WignerSemicircleMoments.lean
import Mathlib
import Definitions.hex_7e.hex_17.Def_Probability_WignerSemicircleMoments
import Theorems.hex_a2.hex_0b.Thm_WignerSemicircle_semicircleMoment_two_mul
/-
Copyright (c) 2026 Harmonic. All rights reserved.
Released under Apache 2.0 license.

# Moments of the Wigner semicircle law are the Catalan numbers

This file establishes the analytic half of the moment method for the Wigner
semicircle law: the `m`-th moment of the standard semicircle distribution
(density `√(4 - x²)/(2π)` on `[-2, 2]`) vanishes for odd `m` and equals the
Catalan number `Cₖ` for `m = 2k`.

The proof runs through the trigonometric substitution `x = 2 sin t`, the
Mathlib reduction formula `integral_sin_pow`, and the Catalan recursion
`(k+2) Cₖ₊₁ = 2(2k+1) Cₖ` extracted from the central binomial coefficients.
-/

open Real intervalIntegral MeasureTheory
open scoped Nat

open WignerSemicircle

noncomputable section



/-! ### Wallis integrals on `[-π/2, π/2]` -/






/-! ### The trigonometric substitution -/




/-! ### Odd moments vanish -/


/-! ### Even moments are Catalan numbers -/




/-! ### Small cases -/






open WignerSemicircle in
theorem solution: semicircleMoment 4 = 2 := by
  have := semicircleMoment_two_mul 2
  norm_num [catalan_two] at this
  simpa using this
