-- Prove2me | Theorems.hex_e6.hex_53.Thm_NullConeJT_ads_null_dilaton_constraint
-- name    : NullConeJT.ads_null_dilaton_constraint
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T05:44:11.103762+00:00
-- url     : https://prove2.me/theorems/e653b244-f524-5b13-9040-8cdcf489a37f
-- title:
--   JT gravity §2.1 — Eliminate the auxiliary field in the null dilaton constraint
-- statement:
--   For a stationary first-order JT interior solution with the specified regularity on the AdS$_2$ chart, the right-going null equation in the coordinate direction $D_+=\partial_\tau+\partial_\sigma$ is $D_+^2\Phi-2\tan\sigma\,D_+\Phi=-(D_+\varphi)^2$. The equation also holds in the closure of the stationary patch wherever the chart stays in the open strip.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.5), null field constraint. https://arxiv.org/html/2611.34924v1#S2.E5

import Definitions.hex_24.hex_b0.Def_NullConeJTDilatonVariation
import Mathlib.Analysis.Calculus.Deriv.Comp

open Filter Set NullConeJT
open scoped ContDiff Topology

theorem NullConeJT.ads_null_dilaton_constraint (D : Set Point) (L : ℝ) (spin : OneForm) (m : Fin 3 → Point → ℝ)
    (φ : Point → ℝ) (boundary : ℝ) (stationary : JTAdsNullStationary D L spin m φ boundary) :
    ∀ p ∈ closure D, |p.2| < Real.pi / 2 →
      rightDerivative (rightDerivative (m 2)) p - 2 * Real.tan p.2 * rightDerivative (m 2) p =
        -((rightDerivative φ p) ^ 2) := by sorry
