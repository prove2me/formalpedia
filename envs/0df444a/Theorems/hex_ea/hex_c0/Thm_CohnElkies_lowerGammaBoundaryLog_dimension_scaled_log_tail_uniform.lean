-- Prove2me | Theorems.hex_ea.hex_c0.Thm_CohnElkies_lowerGammaBoundaryLog_dimension_scaled_log_tail_uniform
-- name    : CohnElkies.lowerGammaBoundaryLog_dimension_scaled_log_tail_uniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:53.711061+00:00
-- url     : https://prove2.me/theorems/eac0fe80-9459-46c7-80ac-facd2e6a0c55
-- title:
--   CohnElkies.lowerGammaBoundaryLog_dimension_scaled_log_tail_uniform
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

theorem CohnElkies.lowerGammaBoundaryLog_dimension_scaled_log_tail_uniform
    {d : ℕ} (hd : 2 ≤ d) {c Y : ℝ}
    (hc : 0 < c) (hY : Y ≠ 0) :
    lowerGammaBoundaryLog ((d : ℝ) / 2)
      (c * Real.sqrt d) (((d : ℝ) / 2) * Y) ≤
      ((d : ℝ) / 2) *
        Real.log (4 * Real.pi * c ^ 2 / |Y|) +
        (1 / 2 : ℝ) *
          Real.log (lowerCoth (Real.pi * |Y| / 2)) := by sorry
