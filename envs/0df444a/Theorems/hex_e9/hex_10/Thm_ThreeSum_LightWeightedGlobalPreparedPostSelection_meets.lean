-- Prove2me | Theorems.hex_e9.hex_10.Thm_ThreeSum_LightWeightedGlobalPreparedPostSelection_meets
-- name    : ThreeSum.LightWeightedGlobalPreparedPostSelection.meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T18:09:53.52728+00:00
-- url     : https://prove2.me/theorems/e9102940-cf1c-44c6-b389-6fbed4846058
-- title:
--   Light Weighted Global Prepared Post Selection: meets
-- statement:
--   The Light Weighted Global Prepared Post Selection construction uses the meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryPreparedPostSelection.lean#L129-L193
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryPreparedPostSelection.lean#L129-L193

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_09.hex_44.Def_Submission_ThreeSum_LightTernaryFinalPreparation
import Definitions.hex_9b.hex_55.Def_Submission_Weighted_Global_LightTernaryPostSelectionClosed
import Definitions.hex_e1.hex_2b.Def_Submission_Weighted_Global_LightTernaryPreparedPostSelection
import Theorems.hex_83.hex_2c.Thm_Light_SolvesN_meets
import Theorems.hex_50.hex_fb.Thm_Light_Solves_meets
import Definitions.hex_a9.hex_f0.Def_WeightedCache3SUM_Alias_fe1d986d2522f297
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Definitions.hex_f4.hex_a7.Def_WeightedCache3SUM_Alias_9c326f345c0ba28d
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Theorems.hex_73.hex_14.Thm_ThreeSum_LightCacheEnumeration_meets
import Definitions.hex_d9.hex_23.Def_WeightedCache3SUM_Alias_cd0e44d57dc54f82
import Theorems.hex_6a.hex_a7.Thm_ThreeSum_LightColoredTwoSum_meets
import Theorems.hex_34.hex_a2.Thm_ThreeSum_LightDeletedTwoSum_meets
import Theorems.hex_1e.hex_4d.Thm_ThreeSum_LightFiniteTable_meets
import Definitions.hex_70.hex_43.Def_WeightedCache3SUM_Alias_54cf43efc96d8adf
import Definitions.hex_cd.hex_d7.Def_WeightedCache3SUM_Alias_eb65baeba73fd57c
import Definitions.hex_36.hex_a6.Def_WeightedCache3SUM_Alias_3b3552e2795ab46d
import Definitions.hex_a4.hex_0e.Def_WeightedCache3SUM_Alias_3252ff1ef14149f2
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_e2.hex_26.Def_WeightedCache3SUM_Alias_d061ef657958844a
import Definitions.hex_b6.hex_b6.Def_WeightedCache3SUM_Alias_e1d95931a2ead3e4
import Theorems.hex_09.hex_58.Thm_ThreeSum_LightModuloCounts_Procs_meets
import Definitions.hex_a2.hex_95.Def_WeightedCache3SUM_Alias_03cdb09d18890d4e
import Theorems.hex_25.hex_ca.Thm_ThreeSum_LightMomentZeroDetector_meets
import Definitions.hex_4e.hex_be.Def_WeightedCache3SUM_Alias_d92129e9a4741fac
import Definitions.hex_0e.hex_d6.Def_WeightedCache3SUM_Alias_aeb4de5e6b301b55
import Theorems.hex_82.hex_26.Thm_ThreeSum_LightOriginalBucketFilter_meets
import Definitions.hex_62.hex_49.Def_WeightedCache3SUM_Alias_375bd97fc128be02
import Definitions.hex_2c.hex_eb.Def_WeightedCache3SUM_Alias_54f2bf19dfb01d66
import Definitions.hex_db.hex_4d.Def_WeightedCache3SUM_Alias_9a4576158068ee52
import Definitions.hex_5a.hex_92.Def_WeightedCache3SUM_Alias_4b4040d8de1fb856
import Definitions.hex_f1.hex_66.Def_WeightedCache3SUM_Alias_32e47c9a32bb047b
import Theorems.hex_0f.hex_33.Thm_ThreeSum_LightReportingAffine_meets
import Definitions.hex_57.hex_69.Def_WeightedCache3SUM_Alias_62113581f113eb47
import Theorems.hex_81.hex_26.Thm_ThreeSum_LightReportingGather_meets
import Definitions.hex_3f.hex_7e.Def_WeightedCache3SUM_Alias_9b3006da0fcbdf4e
import Theorems.hex_8f.hex_c2.Thm_ThreeSum_LightScaleArray_meets
import Theorems.hex_0a.hex_05.Thm_ThreeSum_LightSignedFiniteTable_meets
import Definitions.hex_43.hex_31.Def_WeightedCache3SUM_Alias_db7e3579c631dfa5
import Definitions.hex_c7.hex_4b.Def_WeightedCache3SUM_Alias_8c6e823b5fcef3e6
import Definitions.hex_14.hex_98.Def_WeightedCache3SUM_Alias_3b570d79c28763f9
import Definitions.hex_de.hex_a3.Def_WeightedCache3SUM_Alias_075817043fa4e845
import Definitions.hex_34.hex_65.Def_WeightedCache3SUM_Alias_724c353a3aa82655
import Theorems.hex_04.hex_5c.Thm_ThreeSum_LightSourceResidues_meets
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_86.hex_bf.Thm_ThreeSum_LightTernaryBankAssembly_meets
import Theorems.hex_2e.hex_30.Thm_ThreeSum_LightTernaryCarryApply_meets
import Theorems.hex_29.hex_2e.Thm_ThreeSum_LightTernaryCarryCodes_meets
import Theorems.hex_9a.hex_c2.Thm_ThreeSum_LightTernaryCountFrontend_meets
import Theorems.hex_00.hex_2d.Thm_ThreeSum_LightTernaryDivide_meets
import Theorems.hex_46.hex_ea.Thm_ThreeSum_LightTernaryEnumeration_meets
import Theorems.hex_ac.hex_2a.Thm_ThreeSum_LightTernaryEulerMemo_meets
import Theorems.hex_83.hex_b2.Thm_ThreeSum_LightTernaryEulerMetadata_meets
import Theorems.hex_87.hex_cd.Thm_ThreeSum_LightTernaryEulerRow_meets
import Theorems.hex_09.hex_6f.Thm_ThreeSum_LightTernaryEulerScan_meets
import Theorems.hex_5b.hex_bc.Thm_ThreeSum_LightTernaryFinalPreparation_meets
import Theorems.hex_91.hex_5f.Thm_ThreeSum_LightTernaryFixedChannelLoop_meets
import Theorems.hex_a0.hex_a0.Thm_ThreeSum_LightTernaryGroupBankStep_meets
import Theorems.hex_46.hex_56.Thm_ThreeSum_LightTernaryGroupedBanks_meets
import Theorems.hex_ce.hex_a4.Thm_ThreeSum_LightTernaryGroupedSourceKeys_meets
import Theorems.hex_f4.hex_16.Thm_ThreeSum_LightTernaryGroupedSources_meets
import Theorems.hex_71.hex_a4.Thm_ThreeSum_LightTernaryInversePass_meets
import Theorems.hex_44.hex_d4.Thm_ThreeSum_LightTernaryMetadata_meets
import Theorems.hex_bf.hex_a1.Thm_ThreeSum_LightTernaryMomentAccumulate_meets
import Theorems.hex_2a.hex_48.Thm_ThreeSum_LightTernaryMomentBatch_Procs_meets
import Theorems.hex_a0.hex_ef.Thm_ThreeSum_LightTernaryMomentChannelStep_Procs_meets
import Theorems.hex_3a.hex_57.Thm_ThreeSum_LightTernaryMomentGather_meets
import Theorems.hex_bd.hex_8c.Thm_ThreeSum_LightTernaryMomentRow_Procs_meets
import Theorems.hex_1e.hex_34.Thm_ThreeSum_LightTernaryNearDigits_meets
import Theorems.hex_93.hex_24.Thm_ThreeSum_LightTernaryNearEnumerationMain_meets
import Theorems.hex_2e.hex_b1.Thm_ThreeSum_LightTernaryNearSourceWords_meets
import Theorems.hex_13.hex_b5.Thm_ThreeSum_LightTernaryNearSource_meets
import Theorems.hex_42.hex_50.Thm_ThreeSum_LightTernaryPass_meets
import Theorems.hex_91.hex_8d.Thm_ThreeSum_LightTernaryPhysicalMomentBatch_meets
import Theorems.hex_64.hex_97.Thm_ThreeSum_LightTernaryPredecessorTable_meets
import Theorems.hex_75.hex_1f.Thm_ThreeSum_LightTernaryPredecessor_meets
import Theorems.hex_20.hex_08.Thm_ThreeSum_LightTernaryPreparedState_Snapshot_meets
import Theorems.hex_5a.hex_25.Thm_ThreeSum_LightTernaryProduct_meets
import Theorems.hex_ad.hex_e8.Thm_ThreeSum_LightTernaryQueryLookup_meets
import Theorems.hex_4d.hex_ff.Thm_ThreeSum_LightTernaryRankTable_meets
import Theorems.hex_bb.hex_4c.Thm_ThreeSum_LightTernaryRank_meets
import Theorems.hex_53.hex_5f.Thm_ThreeSum_LightTernaryRowSelector_meets
import Theorems.hex_da.hex_06.Thm_ThreeSum_LightTernaryScalarChannel_meets
import Theorems.hex_b3.hex_4d.Thm_ThreeSum_LightTernarySignedMatrix_Procs_meets
import Theorems.hex_ed.hex_ee.Thm_ThreeSum_LightTernarySignedRow_Procs_meets
import Theorems.hex_56.hex_4b.Thm_ThreeSum_LightTernarySourceHistogram_meets
import Theorems.hex_da.hex_09.Thm_ThreeSum_LightTernarySourceKeys_meets
import Theorems.hex_85.hex_35.Thm_ThreeSum_LightTernaryWantedRowDispatch_meets
import Theorems.hex_77.hex_6b.Thm_ThreeSum_LightTernaryWeightedHistogram_meets
import Definitions.hex_55.hex_b3.Def_WeightedCache3SUM_Alias_7018b9952430b957
import Definitions.hex_55.hex_91.Def_WeightedCache3SUM_Alias_5471e369d555e9e5
import Theorems.hex_87.hex_36.Thm_ThreeSum_LightWeightedBankAssembly_meets
import Theorems.hex_21.hex_4f.Thm_ThreeSum_LightWeightedCost_meets
import Theorems.hex_0c.hex_b9.Thm_ThreeSum_LightWeightedCountFrontend_meets
import Theorems.hex_cc.hex_b2.Thm_ThreeSum_LightWeightedEulerMetadata_meets
import Theorems.hex_9c.hex_d0.Thm_ThreeSum_LightWeightedGlobalCertifiedMomentDriver_meets
import Theorems.hex_ce.hex_ac.Thm_ThreeSum_LightWeightedGlobalCompactReporter_meets
import Theorems.hex_55.hex_82.Thm_ThreeSum_LightWeightedGlobalMomentChannelFactory_meets
import Theorems.hex_cd.hex_8e.Thm_ThreeSum_LightWeightedGlobalMomentReporter_meets
import Theorems.hex_da.hex_9a.Thm_ThreeSum_LightWeightedGlobalPostSelection_meets
import Theorems.hex_79.hex_2b.Thm_ThreeSum_LightWeightedGroupBankStep_meets
import Theorems.hex_91.hex_b1.Thm_ThreeSum_LightWeightedGroupedBanks_meets
import Theorems.hex_2e.hex_0c.Thm_ThreeSum_LightWeightedNearDigits_meets
import Theorems.hex_66.hex_2d.Thm_ThreeSum_LightWeightedNearEnumerationMain_meets
import Theorems.hex_db.hex_34.Thm_ThreeSum_LightWeightedNearSourceWords_meets
import Theorems.hex_78.hex_bd.Thm_ThreeSum_LightWeightedNearSource_meets
import Theorems.hex_e2.hex_bf.Thm_ThreeSum_LightWeightedPredecessorTable_meets
import Theorems.hex_17.hex_be.Thm_ThreeSum_LightWeightedPredecessor_meets
import Theorems.hex_ee.hex_a0.Thm_ThreeSum_LightWeightedPreparedState_Snapshot_meets
import Theorems.hex_79.hex_1e.Thm_ThreeSum_LightWeightedWantedRowDispatch_meets
import Theorems.hex_64.hex_79.Thm_ThreeSum_ReportingHostRelocation_meets

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightWeightedGlobalPreparedPostSelection
open Light LightSubsetAddress LightOriginalSurvivorPair LightOriginalCollisionCleanup
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

theorem ThreeSum.LightWeightedGlobalPreparedPostSelection.meets {lim : Limits} {N d H a b U V detectorU scratch matrix : ℕ}
    (S : WeightedSourceCountExecutionFactory.Setup N) (c : Layout)
    (μ : ℕ → ℤ) (A B C : ℕ → ℤ) (keysB keysC position : ℕ → ℕ)
    (R : Inputs c lim (d+2) U c.L μ A B C keysB keysC)
    (F : ∀ ν,
      Powers ν c.powers c.L →
      (∀ k < c.q, ν (c.histB+k) = (LightHistogram.count keysB k c.nB : ℤ)) →
      (∀ k < c.q, ν (c.histC+k) = (LightHistogram.count keysC k c.nC : ℤ)) →
      Kept μ ν c.powers →
      (∀ x, LightTernaryFinalPreparation.Unwritten c.powers c.L c.histB c.histC c.q x → ν x = μ x) →
      LightWeightedGlobalPostSelection.Certificate S c lim (d+1) H a b U V detectorU scratch matrix ν A B C keysB keysC position) :
    Meets lim (program S H) (libraries S H).length d (args S c scratch matrix) μ (time S H c keysB keysC)
      (fun ret ν => ret = (if ∃ i < c.nA, ∃ j < c.nB, ∃ k < c.nC, C k=A i+B j then 1 else 0 : ℤ) ∧
        Kept μ ν c.powers) := by sorry
