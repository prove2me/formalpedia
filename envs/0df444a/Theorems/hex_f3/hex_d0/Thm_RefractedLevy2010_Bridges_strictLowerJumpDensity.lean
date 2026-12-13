-- Prove2me | Theorems.hex_f3.hex_d0.Thm_RefractedLevy2010_Bridges_strictLowerJumpDensity
-- name    : RefractedLevy2010.Bridges.strictLowerJumpDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:45:21.993707+00:00
-- url     : https://prove2.me/theorems/f3d01d48-54e7-5f5a-900d-79e11f94d3c7
-- title:
--   Lower ruin jump payoff via actual killed occupation
-- statement:
--   Apply predictable jump compensation at or before the lower clock and use the deterministic strict-landing identity.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 900000

theorem RefractedLevy2010.Bridges.strictLowerJumpDensity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))]
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U) (hR : Regular U)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ U 0 ω)
    (hJ : ∀ᵐ ω ∂P, ∀ t > 0, U t ω-leftValue U t ω =
      X.X t ω-Function.leftLim (fun s => X.X s ω) t)
    (q : ℝ) (d : ℝ → ℝ) (hD : HasDensity P U q (lower U 0) d)
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ ω, if lower U 0 ω < ⊤ ∧ U (lower U 0 ω).toNNReal ω < 0 then
      ENNReal.ofReal (Real.exp (-q*(lower U 0 ω).toReal)*f (U (lower U 0 ω).toNNReal ω)*
        g (leftValue U (lower U 0 ω).toNNReal ω)) else 0 ∂P) =
      ∫⁻ y, ENNReal.ofReal (d y) *
        (∫⁻ z in Iio (0 : ℝ), if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0 ∂X.ν)  := by sorry
