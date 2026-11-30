-- Prove2me | Theorems.hex_f9.hex_be.Thm_ThreeSum_LightReportingFrontierStep_time_bound
-- name    : ThreeSum.LightReportingFrontierStep.time_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T14:53:52.755699+00:00
-- url     : https://prove2.me/theorems/f9bedbb1-dc6f-4fe7-9407-ae2771c3ff75
-- title:
--   Light Reporting Frontier Step: time bound
-- statement:
--   The Light Reporting Frontier Step construction uses the time bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightReportingFrontierStep.lean#L249-L256
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightReportingFrontierStep.lean#L249-L256

import Definitions.hex_fd.hex_c6.Def_Submission_ThreeSum_LightReportingPositiveExpand
import Definitions.hex_40.hex_c3.Def_Submission_ThreeSum_ReportingHostPositiveBatch
import Definitions.hex_74.hex_1b.Def_Submission_ThreeSum_LightReportingFrontierStep
import Theorems.hex_cd.hex_d8.Thm_ThreeSum_LightBlockChildrenIndexed_time_bound
import Theorems.hex_11.hex_9e.Thm_ThreeSum_LightBlockChildren_time_bound
import Definitions.hex_78.hex_36.Def_WeightedCache3SUM_Alias_395153661a990775
import Theorems.hex_0f.hex_f4.Thm_ThreeSum_LightBoxSum_time_bound
import Theorems.hex_e2.hex_1e.Thm_ThreeSum_LightCanonicalBoxSum_time_bound
import Theorems.hex_2a.hex_16.Thm_ThreeSum_LightDownsetAddress_time_bound
import Theorems.hex_4a.hex_19.Thm_ThreeSum_LightDownsetSize_time_bound
import Theorems.hex_3b.hex_72.Thm_ThreeSum_LightExplicitSum_time_bound
import Theorems.hex_3e.hex_03.Thm_ThreeSum_LightLeafSum_time_bound
import Theorems.hex_2d.hex_d5.Thm_ThreeSum_LightMaskMinimum_time_bound
import Theorems.hex_d0.hex_31.Thm_ThreeSum_LightMaskUnion_time_bound
import Theorems.hex_d8.hex_aa.Thm_ThreeSum_LightQueryBox_time_bound
import Theorems.hex_ee.hex_c0.Thm_ThreeSum_LightQueryEnumeration_time_bound
import Theorems.hex_23.hex_6d.Thm_ThreeSum_LightQueryWeights_time_bound
import Definitions.hex_98.hex_a5.Def_WeightedCache3SUM_Alias_a98211a6e8223f5f
import Theorems.hex_97.hex_3c.Thm_ThreeSum_LightRadixRows_time_bound
import Theorems.hex_8f.hex_80.Thm_ThreeSum_LightReportingCatalogBatch_time_bound
import Definitions.hex_ff.hex_f8.Def_WeightedCache3SUM_Alias_d9f2c07378eda243
import Theorems.hex_3b.hex_5b.Thm_ThreeSum_LightReportingCatalogLevel_time_bound
import Theorems.hex_e5.hex_c3.Thm_ThreeSum_LightReportingCatalogQuery_time_bound
import Theorems.hex_a8.hex_55.Thm_ThreeSum_LightReportingGatherPair_time_bound
import Theorems.hex_28.hex_e7.Thm_ThreeSum_LightReportingPairRows_time_bound
import Theorems.hex_95.hex_f0.Thm_ThreeSum_LightReportingPositiveExpand_time_bound
import Theorems.hex_44.hex_8e.Thm_ThreeSum_LightReportingPrefixArrays_time_bound
import Theorems.hex_44.hex_f2.Thm_ThreeSum_LightReportingSortedCatalog_time_bound
import Theorems.hex_3a.hex_d5.Thm_ThreeSum_LightReportingSuffixBatch_time_bound
import Definitions.hex_11.hex_9d.Def_WeightedCache3SUM_Alias_aee3f2a8e7e7d37a
import Theorems.hex_6c.hex_7f.Thm_ThreeSum_LightReportingSuffixCatalog_time_bound
import Theorems.hex_9c.hex_68.Thm_ThreeSum_LightReportingSuffixCell_time_bound
import Theorems.hex_16.hex_dc.Thm_ThreeSum_LightReportingSuffixExplicit_time_bound
import Theorems.hex_f2.hex_a7.Thm_ThreeSum_LightReportingSuffixLower_time_bound
import Theorems.hex_e7.hex_ed.Thm_ThreeSum_LightReportingSuffixQueryHost_time_bound
import Theorems.hex_5d.hex_3d.Thm_ThreeSum_LightReportingSuffixQueryIndexed_time_bound
import Definitions.hex_85.hex_b5.Def_WeightedCache3SUM_Alias_d5b1b0bdde74f397
import Theorems.hex_ce.hex_1a.Thm_ThreeSum_LightReportingSuffixSetup_time_bound
import Theorems.hex_d5.hex_a4.Thm_ThreeSum_LightReportingSuffixSum_time_bound
import Definitions.hex_b5.hex_0c.Def_WeightedCache3SUM_Alias_306830be6786141e
import Theorems.hex_0d.hex_d8.Thm_ThreeSum_LightSignedBoxSetup_time_bound
import Theorems.hex_4c.hex_d6.Thm_ThreeSum_LightSignedLeafBatch_time_bound
import Theorems.hex_54.hex_a4.Thm_ThreeSum_LightSignedLeafCell_time_bound
import Theorems.hex_6b.hex_a6.Thm_ThreeSum_LightSignedLeafGeneral_time_bound
import Theorems.hex_58.hex_e9.Thm_ThreeSum_LightSignedLeafTable_time_bound
import Theorems.hex_9a.hex_51.Thm_ThreeSum_LightSignedLeaf_time_bound
import Theorems.hex_bd.hex_b4.Thm_ThreeSum_LightSparseQuery_time_bound
import Theorems.hex_64.hex_5b.Thm_ThreeSum_LightStageLookup_time_bound
import Theorems.hex_12.hex_46.Thm_ThreeSum_LightSubsetEnumerationSetup_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_aa.hex_56.Thm_ThreeSum_LightSubsetSetup_time_bound
import Theorems.hex_7e.hex_b4.Thm_ThreeSum_LightZetaBatch_time_bound
import Theorems.hex_7a.hex_d1.Thm_ThreeSum_LightZetaCell_time_bound
import Definitions.hex_9d.hex_6e.Def_WeightedCache3SUM_Alias_223d9caf4e7f660b
import Definitions.hex_2f.hex_5f.Def_WeightedCache3SUM_Alias_c2a1891cab57c5b2

set_option autoImplicit false
open ThreeSum ThreeSum.LightReportingFrontierStep
open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockIndex BlockMaskLayout BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixOrder LightReportingPrefixCatalog LightReportingSuffixCatalog
open ReportingHostMasks LightBlockChildrenIndexed ReportingHostPositive ReportingHostPositiveBatch
open LightReportingPositiveExpand
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem ThreeSum.LightReportingFrontierStep.time_bound {h J k t n : ℕ} (hk : k < J) (ht : t ≤ residualSize h J (k+1)+1) :
    time h J k t n ≤
      27000*(width h J+1)^3*(LightSparseQuery.queryItems (residualSize h J (k+1)) t+1)*(groupSize h+1)*(n+1) := by sorry
