-- Prove2me | Theorems.hex_f4.hex_e1.Thm_Noba2021_Bridges_gaussianGeneratorDensityCorrection
-- name    : Noba2021.Bridges.gaussianGeneratorDensityCorrection
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:37:43.883042+00:00
-- url     : https://prove2.me/theorems/f4e11b55-4f40-56c3-b4ba-b0a14e1b241a
-- title:
--   Gaussian generator identity upgrades from a.e. to pointwise in the interior
-- statement:
--   With nonzero Gaussian variance solve the generator identity for the second density on the inaction band. Continuity of the other terms preserves the density and gives the exact pointwise equality without changing the exterior representative.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7e.hex_34.Thm_Noba2021_generator_continuous
import Theorems.hex_22.hex_cc.Thm_Noba2021_Bridges_localDensityCorrection
import Mathlib
open MeasureTheory Set ProbabilityTheory Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.gaussianGeneratorDensityCorrection {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (hσ : 0 < M.σ2) (w d e : ℝ → ℝ) (q a : ℝ)
    (hC : Cline2 w d e) (hE : ∀ x ≥ a, e x = 0)
    (hAE : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) a), generator M w d e x-q*w x=0) :
    ∃ E : ℝ → ℝ, Cline2 w d E ∧ (∀ x ≥ a, E x = 0) ∧
      ∀ x ∈ Ioo (0:ℝ) a, generator M w d E x-q*w x=0 := by sorry
