-- Prove2me | Theorems.hex_e2.hex_70.Thm_LoeffenRenaud2010_Bridges_reflected_tilt_denominator
-- name    : LoeffenRenaud2010.Bridges.reflected_tilt_denominator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T09:54:15.520616+00:00
-- url     : https://prove2.me/theorems/e270fc32-26c7-59f9-996e-b22ed00547be
-- title:
--   The reflected tilted denominator is the original scale derivative times the tilt
-- statement:
--   The exponential product rule cancels the scale term against the added tilt term.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Ring

open MeasureTheory Set Kyprianou.Ch08
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.reflected_tilt_denominator (W : ℝ → ℝ) (θ b d : ℝ) (hD : HasDerivAt W d b) :
    derivWithin (tiltedScale θ W) (Ici b) b +
      θ * tiltedScale θ W b = Real.exp (-θ*b) * d := by
  sorry
