-- Prove2me | Theorems.hex_fd.hex_ab.Thm_ThreeSum_WeightedGlobalActualPrefixRuntime_seed_runtime_shape
-- name    : ThreeSum.WeightedGlobalActualPrefixRuntime.seed_runtime_shape
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T17:08:05.459207+00:00
-- url     : https://prove2.me/theorems/fdab4608-c398-49eb-8e52-128095e2403b
-- title:
--   Weighted Global Actual Prefix Runtime: seed runtime shape
-- statement:
--   Exact SeedScore runtime, with its four-way source/count loop and paired
--   potential work included. Only fixed-degree raw-coordinate magnitudes occur
--   in its coefficient.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryActualPrefixRuntime.lean#L631-L690
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryActualPrefixRuntime.lean#L631-L690

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_f0.hex_3d.Def_Submission_ThreeSum_LightTernarySourceHostBudget
import Definitions.hex_a6.hex_c5.Def_Submission_ThreeSum_TernaryWantedDictionaryFiber
import Definitions.hex_a2.hex_52.Def_Submission_Weighted_Global_TernaryArenaQueryTime
import Definitions.hex_ff.hex_f2.Def_Submission_Weighted_Global_TernaryOversizeDimensions
import Definitions.hex_52.hex_cc.Def_Submission_Weighted_Global_TernaryMomentReporterBudget
import Definitions.hex_40.hex_a6.Def_Submission_Weighted_Global_LightTernarySeedControllerBudget
import Definitions.hex_5e.hex_3f.Def_Submission_Weighted_Global_LightTernarySeedScoreFactory
import Definitions.hex_45.hex_6d.Def_Submission_Weighted_Global_TernarySignedPreparationBudget
import Definitions.hex_13.hex_bf.Def_Submission_Weighted_Global_TernaryExtensionBudget
import Definitions.hex_d1.hex_5b.Def_Submission_Weighted_Global_TernaryActualPrefixRuntime
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalActualPrefixRuntime
open Light Real Filter Asymptotics
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalNativeCompleteFrontend
open WeightedGlobalEntropyRates WeightedGlobalDimensionBounds WeightedGlobalOversizePrime
open WeightedGlobalOversizeRates WeightedGlobalOversizeOverhead WeightedGlobalCoverScale
open scoped BigOperators Topology
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
attribute [local instance] Classical.propDecidable

theorem ThreeSum.WeightedGlobalActualPrefixRuntime.seed_runtime_shape {C : LightWeightedGlobalSeedScoreFactory.Config}
    (D : LightWeightedGlobalSeedScoreFactory.Data C) {N : ℕ}
    (host : WeightedSourceCountExecutionFactory.Setup N) (K R S cap V B : ℕ)
    (raws : List ℤ) (words maps : List ℕ)
    (hB : D.bB≤B) (hC : D.bC≤B) (hO : D.bO≤B) :
    LightWeightedGlobalSeedScoreFactory.runtime D host K R S cap V raws words maps≤
      seedCoefficient K C.J C.p B V C.prefixLength*seedVolume D host R S cap raws words maps := by sorry
