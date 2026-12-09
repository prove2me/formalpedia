-- Prove2me | Theorems.hex_db.hex_c0.Thm_Noba2021_Bridges_centeredIndependentNoiseError
-- name    : Noba2021.Bridges.centeredIndependentNoiseError
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:37:27.786141+00:00
-- url     : https://prove2.me/theorems/dbc0faa7-f03f-59f9-850a-a05cbb213f6c
-- title:
--   Uniform weak error from deleting centered independent small jumps
-- statement:
--   Apply the statewise Taylor remainder conditional on the independent base increment. Fubini bounds the difference by the second moment uniformly in the initial reserve.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_15.hex_54.Thm_Noba2021_Bridges_centeredPerturbationTaylorBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.centeredIndependentNoiseError (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (w d : ℝ → ℝ) (x C : ℝ) (L : NNReal) (hw : LipschitzWith L w) (hC : 0 ≤ C)
    (hμ : Integrable (fun y : ℝ => y) μ) (hν : Integrable (fun y : ℝ => y) ν)
    (hE : ∫ y, y ∂ν = 0) (hV : Integrable (fun y : ℝ => y^2) ν)
    (hT : ∀ s y, |w (s+y)-w s-d s*y| ≤ C*y^2) :
    |(∫ p : ℝ × ℝ, w (x+p.1+p.2) ∂(μ.prod ν))-
      (∫ y, w (x+y) ∂μ)| ≤ C*(∫ y, y^2 ∂ν) := by sorry
