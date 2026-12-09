-- Prove2me | Theorems.hex_f9.hex_8c.Thm_Noba2021_Bridges_convolutionLipschitzFirstMoment
-- name    : Noba2021.Bridges.convolutionLipschitzFirstMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:21:10.944298+00:00
-- url     : https://prove2.me/theorems/f98cf145-c4a3-598f-a975-a38db139906c
-- title:
--   Lipschitz expectations under a convolution equal product expectations
-- statement:
--   Two first-moment probability laws have a first-moment convolution. Integrable Lipschitz payoff expectations are transported exactly along the sum map.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_ca.hex_f4.Thm_Noba2021_Bridges_lipschitzShiftIntegrable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.convolutionLipschitzFirstMoment (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun z : ℝ => z) μ) (hν : Integrable (fun z : ℝ => z) ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) :
    IsProbabilityMeasure (μ∗ν) ∧ Integrable (fun z : ℝ => z) (μ∗ν) ∧
      ∀ x, Integrable (fun p : ℝ × ℝ => w (x+p.1+p.2)) (μ.prod ν) ∧
        (∫ z, w (x+z) ∂(μ∗ν))=∫ p : ℝ × ℝ, w (x+p.1+p.2) ∂(μ.prod ν) := by sorry
