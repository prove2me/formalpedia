-- Prove2me | Theorems.hex_ef.hex_61.Thm_PvsNP_shifted_native_equality_probe_width
-- name    : PvsNP.shifted_native_equality_probe_width
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:28:22.066611+00:00
-- url     : https://prove2.me/theorems/ef61e56a-fd47-54ca-bc69-4c905921625f
-- title:
--   An offset equality probe still forces high width at a radix cut
-- statement:
--   For a counter with two width-sized digits, sample the equality indicator of the high and low digits at fixed stride and phase, after adding any time offset. A field-linear factorization separating quotient and remainder at the stride-times-width cut needs inner dimension at least half the digit width whenever the equality pulse is nonzero.
-- source:
--   Native multitape Turing machine trace verification

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.shifted_native_equality_probe_width {F W : Type} [Field F] [Fintype W]
    (width stride offset phase : ℕ) (width_pos : 0 < width) (phase_bound : phase < stride)
    (delta : F) (delta_ne : delta ≠ 0) (pre : ℕ → W → F) (post : W → ℕ → F)
    (agrees : ∀ high low : Fin width,
      let clock := stride * (width * high.val + low.val + offset) + phase
      (∑ z, pre (clock / (stride * width)) z * post z (clock % (stride * width))) =
        if high = low then delta else 0) :
    width ≤ 2 * Fintype.card W := by sorry
