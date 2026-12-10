-- Prove2me | Theorems.hex_e4.hex_01.Thm_Mata2024_Bridges_presentValueHeadTailProduct
-- name    : Mata2024.Bridges.presentValueHeadTailProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:31:58.564846+00:00
-- url     : https://prove2.me/theorems/e401f884-1636-5193-bf0e-3a98a4de1b3b
-- title:
--   Present Value Head Tail Product
-- statement:
--   Present Value Head Tail Product. Exact supporting result for the fixed-barrier regime-switching restart and discounted continuation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.presentValueHeadTailProduct {Ω A U : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace U]
    (P : Measure Ω) (T : Set Ω)
    (μ : Measure A) (ν : Measure U) [SFinite ν]
    (X : Ω → A×U) (hX : Measurable X) (hLaw : (P.restrict T).map X = μ.prod ν)
    (C W : A → ℝ≥0∞) (Y : A → ℝ) (V : ℝ×U → ℝ≥0∞)
    (hC : Measurable C) (hW : Measurable W) (hY : Measurable Y) (hV : Measurable V) :
    (∫⁻ ω in T,C (X ω).1+W (X ω).1 * V (Y (X ω).1,(X ω).2) ∂P) =
      (∫⁻ a,C a*(ν univ) ∂μ) + ∫⁻ a,W a*(∫⁻ u,V (Y a,u) ∂ν) ∂μ := by sorry
