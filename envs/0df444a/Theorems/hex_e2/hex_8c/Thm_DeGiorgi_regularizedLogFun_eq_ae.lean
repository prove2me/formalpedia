-- Prove2me | Theorems.hex_e2.hex_8c.Thm_DeGiorgi_regularizedLogFun_eq_ae
-- name    : DeGiorgi.regularizedLogFun_eq_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:26:33.931568+00:00
-- url     : https://prove2.me/theorems/e28c6dcd-6631-5980-8c3a-1357706bdae4
-- title:
--   De Giorgi: regularized Log Fun eq ae
-- statement:
--   The De Giorgi construction uses the regularized Log Fun eq ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LogGradient.lean#L523-L531
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LogGradient.lean#L523-L531

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Definitions.hex_9e.hex_77.Def_DeGiorgi_Crossover_LocalIntegrability
import Definitions.hex_ee.hex_1b.Def_DeGiorgi_Oscillation
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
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

theorem DeGiorgi.regularizedLogFun_eq_ae
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Ω, 0 < u x)
    {ε : ℝ} (hε : 0 < ε) :
    regularizedLogFun (u := u) hε =ᵐ[volume.restrict Ω]
      (fun x => -Real.log (u x + ε) + Real.log ε) := by sorry
