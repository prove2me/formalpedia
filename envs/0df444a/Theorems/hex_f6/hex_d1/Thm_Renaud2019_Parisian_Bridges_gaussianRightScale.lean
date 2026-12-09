-- Prove2me | Theorems.hex_f6.hex_d1.Thm_Renaud2019_Parisian_Bridges_gaussianRightScale
-- name    : Renaud2019.Parisian.Bridges.gaussianRightScale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:16:25.062158+00:00
-- url     : https://prove2.me/theorems/f6d105cf-3f00-5826-af8b-bce02744e17c
-- title:
--   Gaussian scale derivative extends to the origin
-- statement:
--   Use the right slope and right derivative convergence to extend the scale derivatives continuously to zero.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_0d.hex_2f.Thm_Renaud2019_Parisian_Bridges_rightScaleRegularity
import Theorems.hex_c1.hex_d6.Thm_Renaud2019_Parisian_logconvex_derivatives
import Theorems.hex_6e.hex_0a.Thm_Renaud2019_Parisian_Bridges_derivativeZeroPlusRightLimit
import Theorems.hex_14.hex_7f.Thm_Renaud2019_Parisian_Bridges_gaussianOriginAllDiscounts
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
import Theorems.hex_14.hex_d4.Thm_Noba2018_Periodic_Bridges_unboundedActualOrigin
import Theorems.hex_4a.hex_26.Thm_Noba2018_Periodic_Bridges_actualPureJumpExponentDoubling
import Theorems.hex_5e.hex_7d.Thm_Noba2018_Periodic_Bridges_finiteNegativeActivityBV
import Theorems.hex_ca.hex_f5.Thm_Noba2018_Periodic_gaussianExponentAsymptotics
import Theorems.hex_7b.hex_9f.Thm_AvramDividend_Classical_unbounded_scale_zero_origin_zero_discount

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.gaussianRightScale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hpositiveRoot : 0 < phi L q) (hlc : LogConvexTail L) (hσ : 0 < L.σ) :
    let D (x : ℝ) := if x = 0 then 2/L.σ^2 else deriv W x
    W 0 = 0 ∧ derivZeroPlus W = ((2/L.σ^2 : ℝ) : EReal) ∧
      (∀ x ≥ 0, HasDerivWithinAt W (D x) (Ici 0) x) ∧ ContinuousOn D (Ici 0) := by sorry
