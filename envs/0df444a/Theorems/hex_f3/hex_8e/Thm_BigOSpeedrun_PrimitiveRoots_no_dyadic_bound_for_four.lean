-- Prove2me | Theorems.hex_f3.hex_8e.Thm_BigOSpeedrun_PrimitiveRoots_no_dyadic_bound_for_four
-- name    : BigOSpeedrun.PrimitiveRoots.no_dyadic_bound_for_four
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-13T19:01:00.208437+00:00
-- url     : https://prove2.me/theorems/f38e6b6e-c489-5a84-af22-9997e4a66859
-- title:
--   No dyadic lower bound for primitive-root primes with base 4
-- statement:
--   For every rational $a$, there are no positive constant $c$ and threshold $X\ge 2$ such that $c\,x/(\log x)^a$ lower-bounds the number of primes in $(x,2x)$ for which $4$ is a primitive root, for all $x\ge X$: that count is always empty, since $4$ is a square modulo every prime $p>2$ and so never a primitive root. mvp593/math primitive-roots (Rogerhu12).
-- source:
--   mvp593/math primitive-roots (Apache-2.0; Rogerhu12 credited for exponent one). Retargeted to Lean v4.33.1/Mathlib 0df444a.

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic
import Definitions.hex_d7.hex_a6.Def_PSubmissionControls
set_option autoImplicit false

namespace BigOSpeedrun.PrimitiveRoots

theorem no_dyadic_bound_for_four (a : ℚ) :
    ¬ ∃ c X : ℝ, 0 < c ∧ 2 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      c * x / Real.log x ^ (a : ℝ) ≤ ((openPrimes 4 x).card : ℝ)  := by sorry

end BigOSpeedrun.PrimitiveRoots
