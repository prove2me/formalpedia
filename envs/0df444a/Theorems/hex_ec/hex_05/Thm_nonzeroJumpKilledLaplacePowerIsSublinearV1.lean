-- Prove2me | Theorems.hex_ec.hex_05.Thm_nonzeroJumpKilledLaplacePowerIsSublinearV1
-- name    : nonzeroJumpKilledLaplacePowerIsSublinearV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:30:40.400805+00:00
-- url     : https://prove2.me/theorems/ec05e54b-db43-531d-b54f-112e773f8938
-- title:
--   Positive ladder jump mass forces a stable height exponent below one
-- statement:
--   A killed subordinator height exponent equal to a positive pure power has index strictly below one if its Lévy measure has a positive tail. A finite high-frequency drift slope excludes indices above one. At index one the slope equals the whole coefficient, leaving a strictly positive jump contribution contradictory at parameter one.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.4

import Mathlib
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
open Set Filter MeasureTheory Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem nonzeroJumpKilledLaplacePowerIsSublinearV1
    (eta d C p : ℝ) (H : Measure ℝ) (φ : ℝ → ℝ)
    (hφ : IsKilledLaplaceTriplet eta d H φ) (hC : 0 < C)
    (hH : ∃ u : ℝ, 0 < u ∧ 0 < H (Ioi u))
    (hPow : ∀ r : ℝ, 0 < r → φ r = C*r^p) : p < 1 := by sorry
