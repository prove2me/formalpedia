-- Prove2me | Theorems.hex_ef.hex_4b.Thm_DeGiorgi_superExactShiftReg_deriv_le_rpow_of_pos
-- name    : DeGiorgi.superExactShiftReg_deriv_le_rpow_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:12:27.6644+00:00
-- url     : https://prove2.me/theorems/ef4b9b1f-ec20-5d12-896c-4a1fa9b3d283
-- title:
--   De Giorgi: super Exact Shift Reg deriv le rpow of pos
-- statement:
--   The De Giorgi construction uses the super Exact Shift Reg deriv le rpow of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L178-L191
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L178-L191

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000

theorem DeGiorgi.superExactShiftReg_deriv_le_rpow_of_pos
    {ε a t : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 < t) :
    deriv (superExactShiftReg ε a) t ≤ a * |t| ^ (a - 1) := by sorry
