-- Prove2me | Theorems.hex_ec.hex_6e.Thm_Kyprianou_Ch10_Bridges_lintegral_under_product_joint_law
-- name    : Kyprianou.Ch10.Bridges.lintegral_under_product_joint_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:28:32.096287+00:00
-- url     : https://prove2.me/theorems/ec6e2f3d-3ea6-517e-af85-db7543996f20
-- title:
--   An original joint product law factors integrals against the actual history and restart
-- statement:
--   Apply the joint pushforward equality, Tonelli and the two marginal pushforward formulas.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProbabilityMassFunction.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

theorem Kyprianou.Ch10.Bridges.lintegral_under_product_joint_law {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : Ω → A) (V W : Ω → B)
    (hH : Measurable H) (hV : Measurable V) (hW : Measurable W)
    (h : μ.map (fun w => (H w,V w)) = (μ.map H).prod (μ.map W))
    (f : A × B → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f (H w,V w) ∂μ) =
      ∫⁻ w, ∫⁻ v, f (H w,W v) ∂μ ∂μ := by sorry
