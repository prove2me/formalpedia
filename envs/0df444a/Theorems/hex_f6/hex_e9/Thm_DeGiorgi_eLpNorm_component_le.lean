-- Prove2me | Theorems.hex_f6.hex_e9.Thm_DeGiorgi_eLpNorm_component_le
-- name    : DeGiorgi.eLpNorm_component_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:08:53.715379+00:00
-- url     : https://prove2.me/theorems/f6e91560-5c46-5db2-829a-55d95d4b9c2f
-- title:
--   De Giorgi: e Lp Norm component le
-- statement:
--   The De Giorgi construction uses the e Lp Norm component le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L801-L807
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L801-L807

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.eLpNorm_component_le
    {p : ℝ} (_hp : 0 < p) {F : E → E} {i : Fin d} {μ : Measure E}
    (_hF_aesm : AEStronglyMeasurable F μ) :
    eLpNorm (fun x => F x i) (ENNReal.ofReal p) μ ≤ eLpNorm F (ENNReal.ofReal p) μ := by sorry
