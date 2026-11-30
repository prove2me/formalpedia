-- Prove2me | Theorems.hex_f6.hex_82.Thm_MeasureTheory_upcrossingStrat_eq_zero_or_one_BM8fd8dc52
-- name    : MeasureTheory.upcrossingStrat_eq_zero_or_one_BM8fd8dc52
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:08:59.254596+00:00
-- url     : https://prove2.me/theorems/f6822063-ed15-50a0-99b8-eb2e01cd501f
-- title:
--   Measure Theory: upcrossing Strat eq zero or one
-- statement:
--   The source theorem `MeasureTheory.upcrossingStrat_eq_zero_or_one` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L66-L87

import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}

theorem MeasureTheory.upcrossingStrat_eq_zero_or_one_BM8fd8dc52 (a b : ℝ) (f : ℕ → Ω → ℝ) (N n : ℕ) (ω : Ω) :
    upcrossingStrat a b f N n ω = 0 ∨ upcrossingStrat a b f N n ω = 1 := by sorry
