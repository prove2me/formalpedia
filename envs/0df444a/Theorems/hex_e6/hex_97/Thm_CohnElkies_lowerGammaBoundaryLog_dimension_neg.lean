-- Prove2me | Theorems.hex_e6.hex_97.Thm_CohnElkies_lowerGammaBoundaryLog_dimension_neg
-- name    : CohnElkies.lowerGammaBoundaryLog_dimension_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:53.711061+00:00
-- url     : https://prove2.me/theorems/e6971ed0-864e-48b7-b0fc-0b0f708791d9
-- title:
--   CohnElkies.lowerGammaBoundaryLog_dimension_neg
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | SpherePacking | external Lean 4.33.1 validation; bundle SHA256 ecca43e9570778e44777003bd5984d4ec94cd395fce5324c69b88ac50ad79ed2

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter MeasureTheory Set
open scoped FourierTransform Interval RealInnerProductSpace Topology

theorem CohnElkies.lowerGammaBoundaryLog_dimension_neg
    {d : ℕ} (R : ℝ) {y : ℝ} (hy : y ≠ 0) :
    lowerGammaBoundaryLog ((d : ℝ) / 2) R (-y) =
      lowerGammaBoundaryLog ((d : ℝ) / 2) R y := by sorry
