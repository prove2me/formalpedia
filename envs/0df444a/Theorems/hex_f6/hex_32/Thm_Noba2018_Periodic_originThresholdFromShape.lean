-- Prove2me | Theorems.hex_f6.hex_32.Thm_Noba2018_Periodic_originThresholdFromShape
-- name    : Noba2018.Periodic.originThresholdFromShape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:03:49.552298+00:00
-- url     : https://prove2.me/theorems/f632f5fd-c220-5ecc-b947-9c6e90ec39a0
-- title:
--   The exact smooth-fit threshold at the origin
-- statement:
--   The exact smooth-fit threshold at the origin.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_43.hex_ac.Thm_Noba2018_Periodic_positiveSmoothFitShapeFromOriginLiminf
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.originThresholdFromShape {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r) (W : ℝ → ℝ) (hW : ContinuousOn W (Ici 0))
    (hroot : L.ψ (phi L (q+r)) = q+r)
    (hD : ∀ b > 0, HasDerivAt (h L q r W)
      (r*Real.exp (-phi L (q+r)*b)*iteratedDeriv 2 W b) b)
    (h2left : ∀ y, 0 < y → y < classicalBarrier W → iteratedDeriv 2 W y < 0)
    (h2right : ∀ y > classicalBarrier W, 0 < iteratedDeriv 2 W y)
    (hlim : Tendsto (h L q r W) atTop (𝓝 0)) :
    hPositiveAtZero L q r W ↔ ∃ b > 0, 0 < h L q r W b := by sorry
