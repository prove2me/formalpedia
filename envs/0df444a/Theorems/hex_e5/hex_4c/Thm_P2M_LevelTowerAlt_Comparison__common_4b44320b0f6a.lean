-- Prove2me | Theorems.hex_e5.hex_4c.Thm_P2M_LevelTowerAlt_Comparison__common_4b44320b0f6a
-- name    : P2M_LevelTowerAlt_Comparison__common_4b44320b0f6a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:47:08.225489+00:00
-- url     : https://prove2.me/theorems/e54ce368-fdaa-5654-a349-007b8d08daa0
-- title:
--   P2 M Level Tower Alt Comparison  common 4b44320b0f6a: P2 M Level Tower Alt Comparison  common 4b44320b0f6a
-- statement:
--   The P2 M Level Tower Alt Comparison  common 4b44320b0f6a construction uses the P2 M Level Tower Alt Comparison  common 4b44320b0f6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/PullDegSum.lean#L60-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/PullDegSum.lean#L60-L203

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_84.hex_75.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RootIdxLast
import Definitions.hex_64.hex_b6.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_HtLabelCongr
import Definitions.hex_f2.hex_83.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_JoinNormal
import Definitions.hex_b9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompactDatumIntersectionStatement
import Definitions.hex_09.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionDatumDegreeSumStatement
import Definitions.hex_ca.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptMultihomogFormStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Definitions.hex_18.hex_df.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBoundsStatement
import Definitions.hex_39.hex_64.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_PullDegSum
import Theorems.hex_e2.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_OrLinked_common

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Cmp
open scoped ComplexOrder
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
set_option maxHeartbeats 1000000

theorem P2M_LevelTowerAlt_Comparison__common_4b44320b0f6a (h₁ : LevelFree) (h₂ : MuHodge) : Common := by sorry

alias «LevelTowerAlt».«Comparison₂».«common» := P2M_LevelTowerAlt_Comparison__common_4b44320b0f6a
