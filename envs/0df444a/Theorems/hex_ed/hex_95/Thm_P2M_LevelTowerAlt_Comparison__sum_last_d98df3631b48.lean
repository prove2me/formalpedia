-- Prove2me | Theorems.hex_ed.hex_95.Thm_P2M_LevelTowerAlt_Comparison__sum_last_d98df3631b48
-- name    : P2M_LevelTowerAlt_Comparison__sum_last_d98df3631b48
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:55:20.807481+00:00
-- url     : https://prove2.me/theorems/ed95737f-fe36-58bc-93bc-4f34f7573d65
-- title:
--   P2 M Level Tower Alt Comparison  sum last d98df3631b48: P2 M Level Tower Alt Comparison  sum last d98df3631b48
-- statement:
--   The P2 M Level Tower Alt Comparison  sum last d98df3631b48 construction uses the P2 M Level Tower Alt Comparison  sum last d98df3631b48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/PullDegSum.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/PullDegSum.lean#L37-L46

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H) [Fintype (CMType H)]

theorem P2M_LevelTowerAlt_Comparison__sum_last_d98df3631b48 {M : Type} [AddCommMonoid M] (F : CMType H × Fin (D.p + D.q) → M) :
    ∑ r, (if D.p ≤ (r.2 : ℕ) then F r else 0) = ∑ a, F (lastRoot D a) := by sorry

alias «LevelTowerAlt».«Comparison₂».«sum_last» := P2M_LevelTowerAlt_Comparison__sum_last_d98df3631b48
