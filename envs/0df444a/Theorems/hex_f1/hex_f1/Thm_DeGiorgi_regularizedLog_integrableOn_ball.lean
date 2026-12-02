-- Prove2me | Theorems.hex_f1.hex_f1.Thm_DeGiorgi_regularizedLog_integrableOn_ball
-- name    : DeGiorgi.regularizedLog_integrableOn_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:09.433736+00:00
-- url     : https://prove2.me/theorems/f1f11fcc-c8cd-53d3-940b-e839e9486ceb
-- title:
--   De Giorgi: regularized Log integrable On ball
-- statement:
--   The De Giorgi construction uses the regularized Log integrable On ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L778-L800
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L778-L800

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)

theorem DeGiorgi.regularizedLog_integrableOn_ball
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {x₀ : E} {R : ℝ}
    (hsub : Metric.ball x₀ R ⊆ Metric.ball (0 : E) 1)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (regularizedLogFun (u := u) hε) (Metric.ball x₀ R) volume := by sorry
