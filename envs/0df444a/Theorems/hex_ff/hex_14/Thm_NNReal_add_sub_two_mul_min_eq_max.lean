-- Prove2me | Theorems.hex_ff.hex_14.Thm_NNReal_add_sub_two_mul_min_eq_max
-- name    : NNReal.add_sub_two_mul_min_eq_max
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:13:00.497777+00:00
-- url     : https://prove2.me/theorems/ff14a399-de8b-45cd-8a02-eb9164be4975
-- title:
--   NNReal: add sub two mul min eq max
-- statement:
--   The source theorem `NNReal.add_sub_two_mul_min_eq_max` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/NNReal.lean#L9-L15

import Mathlib.Data.NNReal.Basic



open NNReal

theorem NNReal.add_sub_two_mul_min_eq_max (s t : ℝ≥0) : s + t - 2 * min s t = max (s - t) (t - s) := by sorry
