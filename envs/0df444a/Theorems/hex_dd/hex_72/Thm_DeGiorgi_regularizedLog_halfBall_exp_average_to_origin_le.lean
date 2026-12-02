-- Prove2me | Theorems.hex_dd.hex_72.Thm_DeGiorgi_regularizedLog_halfBall_exp_average_to_origin_le
-- name    : DeGiorgi.regularizedLog_halfBall_exp_average_to_origin_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:33.731661+00:00
-- url     : https://prove2.me/theorems/dd720984-9d3d-5ab4-b84d-44dabafed391
-- title:
--   De Giorgi: regularized Log half Ball exp average to origin le
-- statement:
--   The De Giorgi construction uses the regularized Log half Ball exp average to origin le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L1663-L1956
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L1663-L1956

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
set_option maxHeartbeats 800000

theorem DeGiorgi.regularizedLog_halfBall_exp_average_to_origin_le
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε) :
    let v := regularizedLogMeasurable (A := A) hu_pos hsuper hε
    let p := c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)
    let a := ⨍ z in Metric.ball (0 : E) (1 / 48 : ℝ), v z ∂volume
    let δ := 24 * (2 : ℝ) ^ (d + 1) *
      (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2))
    let Kloc := Real.exp (p * δ) * (1 + C_JN d)
    let Khalf := (Nat.ceil ((97 : ℝ) ^ d) : ℝ) * Kloc
    IntegrableOn (fun z => Real.exp (p * |v z - a|))
      (Metric.ball (0 : E) (1 / 2 : ℝ)) volume ∧
    (⨍ z in Metric.ball (0 : E) (1 / 2 : ℝ),
      Real.exp (p * |v z - a|) ∂volume) ≤ Khalf := by sorry
