-- Prove2me | Theorems.hex_fb.hex_32.Thm_ENNReal_div_le_one_of_le
-- name    : ENNReal.div_le_one_of_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:17:02.844177+00:00
-- url     : https://prove2.me/theorems/fb3221f3-e16d-5dc3-bb21-53e74ea30517
-- title:
--   ENNReal: div le one of le
-- statement:
--   The source theorem `ENNReal.div_le_one_of_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/ENNReal.lean#L22-L27

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal


public section

open ENNReal

open ENNReal

theorem ENNReal.div_le_one_of_le {x y : ℝ≥0∞} (h : x ≤ y) : x / y ≤ 1 := by sorry
