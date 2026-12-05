-- Prove2me | Theorems.hex_f2.hex_2f.Thm_Kyprianou_Ch08_StageB_impulseOccupiedCDFAlgebra
-- name    : Kyprianou.Ch08.StageB.impulseOccupiedCDFAlgebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:49:43.063438+00:00
-- url     : https://prove2.me/theorems/f22fee12-9639-587d-a8fe-696374e4463b
-- title:
--   Geometric reset occupation CDF algebra
-- statement:
--   The two killed interval occupation recurrence equations reduce to a single right secant of a scale primitive.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-- The first killed interval and the identical post-payment cycles have
exactly one scale denominator left after summing their occupation rewards. -/

theorem Kyprianou.Ch08.StageB.impulseOccupiedCDFAlgebra (W J : ℝ → ℝ) (x a y d F₀ F₁ : ℝ)
    (hb : W (a+d) ≠ 0) (hd : W (a+d)-W a ≠ 0)
    (first : F₀ = W (a-x) * J (y+d) / W (a+d) - J (max (y-x) 0) +
      W (a-x) / W (a+d) * F₁)
    (reset : F₁ = W a * J (y+d) / W (a+d) - J y + W a / W (a+d) * F₁) :
    F₀ = W (a-x) * ((J (y+d) - J y) / (W (a+d) - W a)) - J (max (y-x) 0) := by sorry
