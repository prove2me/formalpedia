-- Prove2me | Theorems.hex_f7.hex_d9.Thm_KLP2012_Bridges_infiniteOriginDerivativeAllDiscounts
-- name    : KLP2012.Bridges.infiniteOriginDerivativeAllDiscounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:20:16.160662+00:00
-- url     : https://prove2.me/theorems/f7d9bc82-5280-51c2-bdaf-b5ed47f9663e
-- title:
--   Infinite-activity pure-jump scale derivative at the origin
-- statement:
--   Without a Gaussian part, infinite jump intensity forces the scale derivative to diverge at zero in both variation regimes.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.infiniteOriginDerivativeAllDiscounts
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
  (X.σ = 0 → X.ν (Iio (0 : ℝ)) = ⊤ → Tendsto (deriv W) (𝓝[>] (0 : ℝ)) atTop) := by sorry
