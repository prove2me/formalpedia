-- Prove2me | Theorems.hex_f4.hex_41.Thm_CohnElkies_lower_exp_log_sqrtFactor_integrableOn_Ioi
-- name    : CohnElkies.lower_exp_log_sqrtFactor_integrableOn_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:52.959427+00:00
-- url     : https://prove2.me/theorems/f441d2aa-7d58-4f25-9f03-c73ddd469e23
-- title:
--   CohnElkies.lower_exp_log_sqrtFactor_integrableOn_Ioi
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

theorem CohnElkies.lower_exp_log_sqrtFactor_integrableOn_Ioi
    {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    IntegrableOn
      (fun y : ℝ => Real.exp ((-a) * y) *
        Real.log (Real.sqrt (c ^ 2 + (y / 2) ^ 2)))
      (Ioi (0 : ℝ)) := by sorry
