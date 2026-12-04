-- Prove2me | Theorems.hex_de.hex_b7.Thm_P2M_LevelTowerAlt_Comparison__psh_mono_db0aa71961a1
-- name    : P2M_LevelTowerAlt_Comparison__psh_mono_db0aa71961a1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T12:45:51.811758+00:00
-- url     : https://prove2.me/theorems/deb77594-ae6c-5606-9c19-dc8799595d63
-- title:
--   P2 M Level Tower Alt Comparison  psh mono db0aa71961a1: P2 M Level Tower Alt Comparison  psh mono db0aa71961a1
-- statement:
--   The P2 M Level Tower Alt Comparison  psh mono db0aa71961a1 construction uses the P2 M Level Tower Alt Comparison  psh mono db0aa71961a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoEpsT.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/TendstoEpsT.lean#L17-L26

import Definitions.hex_4a.hex_44.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LevelFree
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Definitions.hex_a6.hex_2f.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushPF
import Definitions.hex_c6.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvCEqZeroIffOfSameOrbit
import Definitions.hex_43.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsomorphicLinesPotentialDifference
import Definitions.hex_6f.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsoLineOnEquivalenceStatement
import Definitions.hex_d0.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HermitianCombinationSmoothConjStatement
import Definitions.hex_99.hex_11.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TendstoEpsT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.Build
open MvPolynomial (rename)
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂

theorem P2M_LevelTowerAlt_Comparison__psh_mono_db0aa71961a1 {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X} {P Θ : LocPot X} (hP : IsPotential A P)
    (hΘ : IsPotential A Θ) (hΘp : IsPosPot A Θ) {c c' : ℝ} (hc : c ≤ c') (h : IsPsh A (P + Θ.rsmul c)) :
    IsPsh A (P + Θ.rsmul c') := by sorry

alias «LevelTowerAlt».«Comparison₂».«psh_mono» := P2M_LevelTowerAlt_Comparison__psh_mono_db0aa71961a1
