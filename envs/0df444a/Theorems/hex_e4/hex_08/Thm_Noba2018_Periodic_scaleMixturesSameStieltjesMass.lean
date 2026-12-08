-- Prove2me | Theorems.hex_e4.hex_08.Thm_Noba2018_Periodic_scaleMixturesSameStieltjesMass
-- name    : Noba2018.Periodic.scaleMixturesSameStieltjesMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:04:27.667475+00:00
-- url     : https://prove2.me/theorems/e408e528-7cb1-5181-8a6c-23c451a02587
-- title:
--   scale Mixtures Same Stieltjes Mass
-- statement:
--   scale Mixtures Same Stieltjes Mass for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_01.hex_e4.Thm_Noba2018_Periodic_laplaceMixtureResolvent

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Any two finite mixing witnesses for the *same* scale have the same
positive-parameter Stieltjes mass. This suffices to transfer inverse moments,
without a separate complex transform uniqueness theorem for the measures. -/

theorem Noba2018.Periodic.scaleMixturesSameStieltjesMass {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (μ ν : Measure ℝ)
    (hμ : ScaleMixture L q W μ) (hν : ScaleMixture L q W ν) :
    ∀ s > 0, (∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂μ) = ∫ t in Ioi (0 : ℝ), (s+t)⁻¹ ∂ν := by sorry
