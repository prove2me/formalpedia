-- Prove2me | Theorems.hex_e0.hex_9f.Thm_DeGiorgi_crossover_average_abs_sub_average_rescale_ball_radius
-- name    : DeGiorgi.crossover_average_abs_sub_average_rescale_ball_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:24:18.047341+00:00
-- url     : https://prove2.me/theorems/e09fa905-d567-513e-b983-7a28cccf353e
-- title:
--   De Giorgi: crossover average abs sub average rescale ball radius
-- statement:
--   The De Giorgi construction uses the crossover average abs sub average rescale ball radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LocalIntegrability.lean#L517-L526
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LocalIntegrability.lean#L517-L526

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Definitions.hex_ee.hex_1b.Def_DeGiorgi_Oscillation
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
import Definitions.hex_87.hex_4f.Def_DeGiorgi_SobolevPoincare
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_9e.hex_77.Def_DeGiorgi_Crossover_LocalIntegrability
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)
omit [NeZero d]

theorem DeGiorgi.crossover_average_abs_sub_average_rescale_ball_radius
    {u : E → ℝ} {x₀ : E} {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) :
    ⨍ z in Metric.ball (0 : E) ρ,
        |u (x₀ + R • z) - ⨍ y in Metric.ball x₀ (R * ρ), u y ∂volume| ∂volume =
      ⨍ x in Metric.ball x₀ (R * ρ),
        |u x - ⨍ y in Metric.ball x₀ (R * ρ), u y ∂volume| ∂volume := by sorry
