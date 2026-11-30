-- Prove2me | Theorems.hex_e4.hex_64.Thm_GlobalTheory_ArcPoint_eventually_of_mul
-- name    : GlobalTheory.ArcPoint.eventually_of_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:25:55.156524+00:00
-- url     : https://prove2.me/theorems/e464188f-a29f-5f71-9f57-58377025b872
-- title:
--   Arc Point: eventually of mul
-- statement:
--   The Arc Point construction uses the eventually of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ChartCoordinatesHasSum.lean#L70-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ChartCoordinatesHasSum.lean#L70-L81

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_20.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ChartCoordinatesHasSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Conv GlobalTheory.Points
open scoped LaurentSeries PowerSeries

theorem GlobalTheory.ArcPoint.eventually_of_mul {s t : ℂ⸨X⸩} {v u : ℂ → ℂ}
    (hst : ∀ᶠ w in upI, (s * t, v w * u w) ∈ sumRing w) (ht : ∀ᶠ w in upI, (t, u w) ∈ sumRing w)
    (h0 : t ≠ 0) : ∀ᶠ w in upI, (s, v w) ∈ sumRing w := by sorry
