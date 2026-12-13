-- Prove2me | Theorems.hex_dd.hex_df.Thm_RefractedLevy2010_Bridges_jumpTailLIntegralToReal
-- name    : RefractedLevy2010.Bridges.jumpTailLIntegralToReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:05:29.346168+00:00
-- url     : https://prove2.me/theorems/dddf587f-e051-5b3a-a001-4d8c06f95902
-- title:
--   Convert a nonnegative killed jump integral to the real jump hazard
-- statement:
--   Convert a nonnegative killed jump integral to the real jump hazard.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.jumpTailLIntegralToReal (ν : Measure ℝ) (hν : IsLevyMeasure ν) (D : ℝ → ℝ)
    (hD0 : ∀ y<0,D y=0)
    (hD : ∀ᵐ y ∂(volume : Measure ℝ),0≤D y)
    (hI : IntegrableOn (fun y => D y*(ν (Iio (-y))).toReal) (Ioi 0)) :
    (∫⁻ y,ENNReal.ofReal (D y)*ν (Iio 0 ∩ {z | y+z<0})).toReal =
      (∫ y in Ioi (0:ℝ),D y*(ν (Iio (-y))).toReal)  := by sorry
