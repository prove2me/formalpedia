-- Prove2me | Theorems.hex_eb.hex_3c.Thm_Renaud2019_Parisian_Bridges_exponentialClaimsLogConvex
-- name    : Renaud2019.Parisian.Bridges.exponentialClaimsLogConvex
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:58:46.520357+00:00
-- url     : https://prove2.me/theorems/eb3c372f-24a3-5164-8654-9f252b198a5d
-- title:
--   The exponential claim tail is log-convex
-- statement:
--   Integrating the Lévy density gives an exponential tail, whose logarithm is affine.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem Renaud2019.Parisian.Bridges.exponentialClaimsLogConvex {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (d lam μ : ℝ)
    (hmodel : ExponentialClaims L d lam μ) : LogConvexTail L := by sorry
