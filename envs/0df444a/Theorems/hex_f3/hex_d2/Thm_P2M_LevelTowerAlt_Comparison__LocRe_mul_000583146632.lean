-- Prove2me | Theorems.hex_f3.hex_d2.Thm_P2M_LevelTowerAlt_Comparison__LocRe_mul_000583146632
-- name    : P2M_LevelTowerAlt_Comparison__LocRe_mul_000583146632
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:43:33.883168+00:00
-- url     : https://prove2.me/theorems/f3d21bca-742f-59c6-a699-89c296e9e09c
-- title:
--   P2 M Level Tower Alt Comparison  Loc Re mul 000583146632: P2 M Level Tower Alt Comparison  Loc Re mul 000583146632
-- statement:
--   The P2 M Level Tower Alt Comparison  Loc Re mul 000583146632 construction uses the P2 M Level Tower Alt Comparison  Loc Re mul 000583146632 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsPshPull.lean#L56-L58

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_10.hex_2d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBound
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_3b.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviPullEq
import Definitions.hex_3d.hex_0e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsPshPull
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelTowerAlt LevelTowerAlt.Comparison₂
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
variable {e e' : ℕ} {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {A : FinHolAtlas e X} {A' : FinHolAtlas e' Z}

theorem P2M_LevelTowerAlt_Comparison__LocRe_mul_000583146632 {u : X → ℝ} {x : X} (h : LocRe A u x) (c : ℝ) : LocRe A (fun y => c * u y) x := by sorry

alias «LevelTowerAlt».«Comparison₂».«LocRe».«mul» := P2M_LevelTowerAlt_Comparison__LocRe_mul_000583146632
