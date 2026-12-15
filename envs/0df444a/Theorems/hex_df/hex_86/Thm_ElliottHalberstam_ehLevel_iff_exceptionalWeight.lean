-- Prove2me | Theorems.hex_df.hex_86.Thm_ElliottHalberstam_ehLevel_iff_exceptionalWeight
-- name    : ElliottHalberstam.ehLevel_iff_exceptionalWeight
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:48.290499+00:00
-- url     : https://prove2.me/theorems/df8681d4-ce20-5db4-a9c6-34a49f5dfecf
-- title:
--   EH(θ) is equivalent to a bound on the exceptional weight
-- statement:
--   For `σ < 1/2` and `θ ≤ 1`, the level-`θ` Elliott–Halberstam estimate `EHLevel θ` holds if and only if `ExceptionalWeightBound σ θ`: the total reciprocal-totient weight of the exceptional moduli in the window above `x^σ` saves every power of `log x`.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/ExceptionalModuli.lean#L132-L171

import Mathlib
import Definitions.hex_f3.hex_69.Def_EH_ExceptionalModuli

open Finset
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.ehLevel_iff_exceptionalWeight {σ θ : ℝ} (hσ : σ < 1 / 2) (hθ : θ ≤ 1) :
    EHLevel θ ↔ ExceptionalWeightBound σ θ := by sorry
