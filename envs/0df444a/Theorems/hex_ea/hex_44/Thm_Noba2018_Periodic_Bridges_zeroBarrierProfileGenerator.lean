-- Prove2me | Theorems.hex_ea.hex_44.Thm_Noba2018_Periodic_Bridges_zeroBarrierProfileGenerator
-- name    : Noba2018.Periodic.Bridges.zeroBarrierProfileGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:40:05.0296+00:00
-- url     : https://prove2.me/theorems/ea44f172-6fef-5921-8b42-c72d80c8585d
-- title:
--   Actual generator of a zero periodic barrier profile
-- statement:
--   Use the exact zero-barrier scale reduction and the three scale-generator identities.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_72.hex_4c.Thm_Noba2018_Periodic_Bridges_periodic_profile_below_barrier_and_zero_barrier
import Theorems.hex_40.hex_89.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLinearCombination
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.zeroBarrierProfileGenerator {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q r : ℝ)
    (W V : ℝ → ℝ) (hVneg : ∀ t < 0, V t = 0)
    (hConv : ∀ t, V t-W t = r*convolution W V 0 t)
    (x : ℝ) (hx : 0 < x)
    (hI : L.GeneratorIntegrable V x ∧ L.GeneratorIntegrable (Wbar V) x ∧
      L.GeneratorIntegrable (Wdouble V) x)
    (hC : ContDiffAt ℝ 2 V x ∧ ContDiffAt ℝ 2 (Wbar V) x ∧ ContDiffAt ℝ 2 (Wdouble V) x)
    (hG : discountedGenerator L q V x = r*V x ∧
      discountedGenerator L q (Wbar V) x = 1+r*Wbar V x ∧
      discountedGenerator L q (Wdouble V) x = x+r*Wdouble V x) :
    discountedGenerator L q (profile L q r W V 0) x =
      -r*(x + profile L q r W V 0 0-profile L q r W V 0 x) := by sorry
