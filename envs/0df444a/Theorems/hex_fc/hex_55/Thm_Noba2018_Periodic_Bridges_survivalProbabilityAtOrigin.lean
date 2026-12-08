-- Prove2me | Theorems.hex_fc.hex_55.Thm_Noba2018_Periodic_Bridges_survivalProbabilityAtOrigin
-- name    : Noba2018.Periodic.Bridges.survivalProbabilityAtOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:40:47.553546+00:00
-- url     : https://prove2.me/theorems/fc55a955-f263-5b5f-b06c-bd00d407c369
-- title:
--   Survival Probability At Origin
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.survivalProbabilityAtOrigin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → ℝ≥0∞) (hτ : Measurable τ) (hpos : ∀ᵐ w ∂P, 0 < τ w) :
    Tendsto (fun t : ℝ => P.real {w | ENNReal.ofReal t < τ w}) (𝓝[>] (0:ℝ)) (𝓝 1) := by sorry
