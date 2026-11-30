-- Prove2me | Theorems.hex_f4.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_logBound_term_nonneg
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeMetric.logBound_term_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:00:55.755214+00:00
-- url     : https://prove2.me/theorems/f4b26000-4701-5f88-b61d-87b54b4aa53d
-- title:
--   Hodge Metric: log Bound term nonneg
-- statement:
--   The Hodge Metric construction uses the log Bound term nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramComparisonBound.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramComparisonBound.lean#L13-L19

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_c1.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogBoundEventuallyBounds
import Definitions.hex_13.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramComparisonBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric

theorem GlobalTheory.CompanionTheory.Ar.HodgeMetric.logBound_term_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 0 ≤ Real.log (1 / x ^ 2) := by sorry
