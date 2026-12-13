-- Prove2me | Theorems.hex_e7.hex_0b.Thm_BigOSpeedrun_PrimitiveRoots_not_bound_of_lt_one
-- name    : BigOSpeedrun.PrimitiveRoots.not_bound_of_lt_one
-- status  : Proved
-- author  : @Max Petersen
-- created : 2026-12-13T19:01:29.492577+00:00
-- url     : https://prove2.me/theorems/e70b7967-c3b4-5d96-970d-532efc469912
-- title:
--   Exponent below one is impossible for primitive-root prime counts
-- statement:
--   For every rational $a<1$, there is no choice of constants making $c\,x/(\log x)^a$ a lower bound for the number of dyadic-interval primes with primitive root $b$, simultaneously for all non-square bases $b\ne -1$: Chebyshev's upper bound $\theta(2x)\le (\log 4)(2x)$ contradicts any exponent below one. mvp593/math primitive-roots (Rogerhu12).
-- source:
--   mvp593/math primitive-roots (Apache-2.0; Rogerhu12 credited for exponent one). Retargeted to Lean v4.33.1/Mathlib 0df444a.

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic
import Definitions.hex_d7.hex_a6.Def_PSubmissionControls
set_option autoImplicit false

namespace BigOSpeedrun.PrimitiveRoots

theorem not_bound_of_lt_one {a : ℚ} (ha : a < 1) : ¬ Bound a  := by sorry

end BigOSpeedrun.PrimitiveRoots
