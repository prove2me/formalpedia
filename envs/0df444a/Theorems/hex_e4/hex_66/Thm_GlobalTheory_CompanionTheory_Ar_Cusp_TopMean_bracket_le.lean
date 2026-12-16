-- Prove2me | Theorems.hex_e4.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_TopMean_bracket_le
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.TopMean.bracket_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:58:09.912909+00:00
-- url     : https://prove2.me/theorems/e466ee74-5c07-500b-9413-77bd5f70c243
-- title:
--   Top Mean: bracket le
-- statement:
--   The Top Mean construction uses the bracket le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspVolumeSum.lean#L18-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspVolumeSum.lean#L18-L42

import Mathlib
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_30.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBounds
import Definitions.hex_6f.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CuspWeightIntegrableOnFundamentalSetStatement
import Definitions.hex_34.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeLeftStatement
import Definitions.hex_da.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeRightStatement
import Definitions.hex_c7.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeMiddleStatement
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_9b.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory.CompanionTheory.Ar.Cusp.TopMean

theorem GlobalTheory.CompanionTheory.Ar.Cusp.TopMean.bracket_le (f j' B : ℕ) (rd L : ℝ) (hrd : 2 ≤ rd) (hf : 1 ≤ f) (hj : 1 ≤ j')
    (hB : 2 * f * j' ≤ B) (hB64 : 64 ≤ B) :
    6 + Real.log (2 * (f : ℝ) * rd) + Real.log (2 * (f : ℝ) * j' * rd) ≤
      4 * (Real.log ((B : ℝ) * rd) + |L|) := by sorry
