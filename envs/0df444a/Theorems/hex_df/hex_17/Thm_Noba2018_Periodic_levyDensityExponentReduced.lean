-- Prove2me | Theorems.hex_df.hex_17.Thm_Noba2018_Periodic_levyDensityExponentReduced
-- name    : Noba2018.Periodic.levyDensityExponentReduced
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:57:06.774479+00:00
-- url     : https://prove2.me/theorems/df174d1b-0664-5f14-87b3-94d05edbe966
-- title:
--   Levy density exponent reduced
-- statement:
--   Cancel the matched compensation terms in the actual Lévy density exponent and retain genuine integrability.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Theorems.hex_27.hex_ba.Thm_AvramDividend_Classical_exp_compensated_jump_min_sq_bound
import Theorems.hex_d1.hex_1b.Thm_Noba2018_Periodic_reflectLevyDensity

open Noba2018.Periodic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- The actual Lévy density integrates at large jumps. The drift and truncation
terms cancel in the precise positive-root divided difference; only the
nonnegative reflected compensated kernel and Gaussian term remain. -/

theorem Noba2018.Periodic.levyDensityExponentReduced {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (π : ℝ → ℝ) (hπ : KLP2012.LevyDensity L π) (a : ℝ) (ha : 0 < a) :
    IntegrableOn π (Ioi 1) ∧
    ∀ s > 0, s ≠ a →
      let K (j : ℝ) := (Real.exp (-s*j)-Real.exp (-a*j))/(s-a)+(1-Real.exp (-a*j))/a
      IntegrableOn (fun j => K j*π j) (Ioi 0) ∧
      (L.ψ s-L.ψ a)/(s-a) = L.ψ a/a+(L.σ^2/2)*s+∫ j in Ioi (0 : ℝ), K j*π j := by sorry
