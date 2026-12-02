-- Prove2me | Theorems.hex_dc.hex_19.Thm_DeGiorgi_IsSolution_neg_ball
-- name    : DeGiorgi.IsSolution.neg_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:27:15.916906+00:00
-- url     : https://prove2.me/theorems/dc19f0d0-fddd-553e-8571-2a805fa58042
-- title:
--   Is Solution: neg ball
-- statement:
--   The Is Solution construction uses the neg ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L619-L624
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L619-L624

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

theorem DeGiorgi.IsSolution.neg_ball
    {c : E} {r : ℝ} (hr : 0 < r)
    {A : EllipticCoeff d (Metric.ball c r)} {u : E → ℝ}
    (hsol : IsSolution A u) :
    IsSolution A (fun x => -u x) := by sorry
