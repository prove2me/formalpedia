-- Prove2me | Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
-- name    : Noba2018.Periodic.cmScaleMixture
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:56:21.129582+00:00
-- url     : https://prove2.me/theorems/e6fb0c04-aa74-5ae5-aebc-c0f1e4e40efb
-- title:
--   Cm scale mixture
-- statement:
--   Derive the finite positive scale-mixture representation from the actual completely monotone Lévy density.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_fc.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_bernsteinRepresentation
import Theorems.hex_df.hex_17.Thm_Noba2018_Periodic_levyDensityExponentReduced
import Theorems.hex_30.hex_64.Thm_Noba2018_Periodic_levyBernsteinWitness
import Theorems.hex_9d.hex_ee.Thm_Noba2018_Periodic_pickReductionFromBernstein
import Theorems.hex_d3.hex_06.Thm_Noba2018_Periodic_pickReciprocal
import Theorems.hex_f6.hex_74.Thm_Noba2018_Periodic_compactStieltjesFromPick
import Theorems.hex_44.hex_05.Thm_Noba2018_Periodic_scaleResolventFromPick
import Theorems.hex_2d.hex_12.Thm_Noba2018_Periodic_scaleMixtureFromLaplaceResolvent

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Source-faithful ordinary scale mixture, obtained from the model's actual
completely monotone Lévy density via Bernstein and the compact Stieltjes theorem. -/

theorem Noba2018.Periodic.cmScaleMixture {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (hα : 0 < phi L q) (hroot : L.ψ (phi L q) = q)
    (hdom : ∀ s > phi L q, q < L.ψ s) :
    0 < deriv L.ψ (phi L q) ∧ ∃ μ : Measure ℝ, ScaleMixture L q W μ ∧
      IntegrableOn (fun t : ℝ => t⁻¹) (Ioi 0) μ ∧
      (∫ t in Ioi (0 : ℝ), t⁻¹ ∂μ) = q⁻¹ - (phi L q*deriv L.ψ (phi L q))⁻¹ := by sorry
