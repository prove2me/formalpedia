-- Prove2me | Theorems.hex_e5.hex_5b.Thm_GlobalTheory_CurveDens_angleForm_alg
-- name    : GlobalTheory.CurveDens.angleForm_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:11:50.38616+00:00
-- url     : https://prove2.me/theorems/e55b9f4d-9663-5d3e-a326-e14e24fc1177
-- title:
--   Curve Dens: angle Form alg
-- statement:
--   The Curve Dens construction uses the angle Form alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAngleFormReEq.lean#L15-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAngleFormReEq.lean#L15-L56

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_8a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAngleFormReEq
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveDens

theorem GlobalTheory.CurveDens.angleForm_alg (n : ℕ) (q P D H β β' L L' : ℂ) (a a' : ℝ) (ha : 0 < a) (ha' : 0 < a')
    (Qi dQi dv R dR : ℂ)
    (hQi : Qi = (((a * a')⁻¹ : ℝ) : ℂ))
    (hdQi : dQi = (((-((a * a') ^ 2)⁻¹ : ℝ) : ℂ)) *
      ((a : ℂ) * ((a' : ℂ) * starRingEnd ℂ β') + (a : ℂ) * starRingEnd ℂ β * (a' : ℂ)))
    (hdv : dv = q * starRingEnd ℂ q * dQi + (q * starRingEnd ℂ P + D * starRingEnd ℂ q) * Qi)
    (hR : R = starRingEnd ℂ q * (P - q * β') - q * (starRingEnd ℂ D - starRingEnd ℂ q * β))
    (hdR : dR = (starRingEnd ℂ q * (H - (q * L' + D * β')) + starRingEnd ℂ P * (P - q * β')) -
          (q * (starRingEnd ℂ H - (starRingEnd ℂ q * L + starRingEnd ℂ P * β)) +
            D * (starRingEnd ℂ D - starRingEnd ℂ q * β))) :
    ((((‖q‖ ^ 2 / (a * a')) ^ n : ℝ) : ℂ) * (R * dQi + dR * Qi) +
      (((n : ℝ) * (‖q‖ ^ 2 / (a * a')) ^ (n - 1) : ℝ) : ℂ) * dv * (R * Qi)).re =
    (n + 1) * (‖q‖ ^ 2 / (a * a')) ^ n * ((‖P - q * β'‖ ^ 2 - ‖D - q * starRingEnd ℂ β‖ ^ 2) / (a * a')) +
      (‖q‖ ^ 2 / (a * a')) ^ (n + 1) * (L.re - L'.re) := by sorry
