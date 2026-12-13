-- Prove2me | Theorems.hex_fa.hex_c2.Thm_KLP2012_Bridges_pureJumpUnboundedOrigin
-- name    : KLP2012.Bridges.pureJumpUnboundedOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:44:00.403777+00:00
-- url     : https://prove2.me/theorems/fac24af7-d507-5569-aa97-0989a3a1d799
-- title:
--   All zero and positive discounts have infinite initial scale derivative for pure-jump unbounded variation
-- statement:
--   All zero and positive discounts have infinite initial scale derivative for pure-jump unbounded variation.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem KLP2012.Bridges.pureJumpUnboundedOrigin {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0≤q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hσ : X.σ=0) (hB : ¬X.BoundedVariation) :
    Tendsto (deriv W) (𝓝[>] (0:ℝ)) atTop  := by sorry
