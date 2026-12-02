-- Prove2me | Theorems.hex_f7.hex_15.Thm_DeGiorgi_IsSolution_sub_const_ball
-- name    : DeGiorgi.IsSolution.sub_const_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:26:46.518922+00:00
-- url     : https://prove2.me/theorems/f715d2cd-11bf-5179-a851-72870376d9e6
-- title:
--   Is Solution: sub const ball
-- statement:
--   The Is Solution construction uses the sub const ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L570-L575
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L570-L575

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.IsSolution.sub_const_ball
    {c : E} {r : ℝ} (hr : 0 < r)
    {A : EllipticCoeff d (Metric.ball c r)} {u : E → ℝ}
    (hsol : IsSolution A u) (k : ℝ) :
    IsSolution A (fun x => u x - k) := by sorry
