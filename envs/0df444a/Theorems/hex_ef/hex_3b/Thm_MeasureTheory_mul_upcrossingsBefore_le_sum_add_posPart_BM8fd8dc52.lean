-- Prove2me | Theorems.hex_ef.hex_3b.Thm_MeasureTheory_mul_upcrossingsBefore_le_sum_add_posPart_BM8fd8dc52
-- name    : MeasureTheory.mul_upcrossingsBefore_le_sum_add_posPart_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:05:08.86018+00:00
-- url     : https://prove2.me/theorems/ef3bc814-58f6-5d5c-a64d-18c38e378612
-- title:
--   Measure Theory: mul upcrossings Before le sum add pos Part
-- statement:
--   The source theorem `MeasureTheory.mul_upcrossingsBefore_le_sum_add_posPart` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L89-L122

import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}

theorem MeasureTheory.mul_upcrossingsBefore_le_sum_add_posPart_BM8fd8dc52 (hab : a < b) :
    (b - a) * upcrossingsBefore a b f N ω ≤
      (∑ k ∈ Finset.range N, upcrossingStrat a b f N k ω * (f (k + 1) - f k) ω) + (a - f N ω)⁺ := by sorry
