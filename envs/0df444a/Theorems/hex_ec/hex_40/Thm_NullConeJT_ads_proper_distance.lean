-- Prove2me | Theorems.hex_ec.hex_40.Thm_NullConeJT_ads_proper_distance
-- name    : NullConeJT.ads_proper_distance
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T05:16:15.000132+00:00
-- url     : https://prove2.me/theorems/ec40800e-7fe8-5ae0-ba2e-d5e661ad66e4
-- title:
--   JT gravity §2.1 — Proper distance on an AdS₂ slice
-- statement:
--   In the explicit AdS$_2$ chart of Eq. (2.3), the speed of the constant-time coordinate curve is $L/cossigma$. Its oriented integral from the center is $Lint_0^sigmasec s,mathrm ds=L,operatorname{arsinh}(	ansigma)$ for $|sigma|<pi/2$. This signed distance is odd and has derivative $Lsecsigma$. The length of the centered slice between the two corners equals twice the distance to the right corner, independently of the constant time at which that distance is evaluated.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.4a). https://arxiv.org/html/2611.34924v1#S2.E4.1

import Definitions.hex_4a.hex_f2.Def_NullConeJTClockGeometry
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter MeasureTheory Set NullConeJT

theorem NullConeJT.ads_proper_distance (L σS : ℝ) (radius : 0 < L) (cornerPos : 0 < σS)
    (cornerDomain : σS < Real.pi / 2) :
    ∀ τ,
      (∀ σ, |σ| < Real.pi / 2 →
        sliceSpeed L τ σ = L / Real.cos σ ∧
        properDistance L τ σ = L * (∫ s in 0..σ, (Real.cos s)⁻¹) ∧
        properDistance L τ σ = L * Real.arsinh (Real.tan σ) ∧
        HasDerivAt (properDistance L τ) (L / Real.cos σ) σ ∧
        properDistance L τ (-σ) = -properDistance L τ σ) ∧
      diamondWidth L σS = 2 * properDistance L τ σS := by sorry
