-- Prove2me | Theorems.hex_ea.hex_22.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalGlobalPreludeProof_meets
-- name    : WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalGlobalPreludeProof.meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T11:46:56.535276+00:00
-- url     : https://prove2.me/theorems/ea2285f7-a0c6-4207-a104-d6475d16f304
-- title:
--   meets
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/LightTernaryGlobalPreludeProof.lean#L86-L278
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Global/LightTernaryGlobalPreludeProof.lean#L86-L278

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_d2.hex_5d.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryGlobalPrelude
import Definitions.hex_15.hex_97.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_LightTernaryGlobalPreludeProof
import Theorems.hex_32.hex_62.Thm_ThreeSum_LightArgumentTable_meets
import Definitions.hex_1a.hex_d1.Def_WeightedCache3SUM_Alias_d9563e39a04084e5
import Definitions.hex_92.hex_3d.Def_WeightedCache3SUM_Alias_d7235e9f603abd3f
import Theorems.hex_20.hex_ef.Thm_ThreeSum_LightCoefficientDecode_meets
import Theorems.hex_a6.hex_7f.Thm_ThreeSum_LightExtensionFactorCheck_Procs_meets
import Theorems.hex_39.hex_b4.Thm_ThreeSum_LightExtensionFactorPredicate_Procs_meets
import Theorems.hex_0e.hex_7a.Thm_ThreeSum_LightExtensionMultiplyCell_meets
import Theorems.hex_1b.hex_07.Thm_ThreeSum_LightExtensionMultiplyTable_meets
import Theorems.hex_cb.hex_0e.Thm_ThreeSum_LightExtensionQuotientPredicate_Procs_meets
import Theorems.hex_3c.hex_c7.Thm_ThreeSum_LightExtensionSeedMatrix_meets
import Theorems.hex_ca.hex_70.Thm_ThreeSum_LightExtensionSeedRow_meets
import Theorems.hex_1e.hex_4d.Thm_ThreeSum_LightFiniteTable_meets
import Definitions.hex_a4.hex_0e.Def_WeightedCache3SUM_Alias_3252ff1ef14149f2
import Definitions.hex_ba.hex_41.Def_WeightedCache3SUM_Alias_737c7144994f79de
import Definitions.hex_a9.hex_c5.Def_WeightedCache3SUM_Alias_de0ba8c01a8a208c
import Definitions.hex_4e.hex_be.Def_WeightedCache3SUM_Alias_d92129e9a4741fac
import Theorems.hex_c3.hex_a9.Thm_ThreeSum_LightNaturalDot_meets
import Definitions.hex_2c.hex_eb.Def_WeightedCache3SUM_Alias_54f2bf19dfb01d66
import Definitions.hex_db.hex_4d.Def_WeightedCache3SUM_Alias_9a4576158068ee52
import Theorems.hex_1c.hex_4d.Thm_ThreeSum_LightPairSearch_meets
import Theorems.hex_b1.hex_11.Thm_ThreeSum_LightPolynomialCoefficient_meets
import Theorems.hex_c0.hex_16.Thm_ThreeSum_LightPolynomialProductArray_meets
import Theorems.hex_36.hex_5d.Thm_ThreeSum_LightPolynomialProductCheck_meets
import Theorems.hex_f7.hex_c9.Thm_ThreeSum_LightPolynomialQuotientCheck_Procs_meets
import Theorems.hex_23.hex_5f.Thm_ThreeSum_LightPrimeAddArray_meets
import Definitions.hex_fc.hex_ce.Def_WeightedCache3SUM_Alias_e6a24ed55341e959
import Theorems.hex_52.hex_ea.Thm_ThreeSum_LightScales_Procs_meets
import Definitions.hex_e5.hex_64.Def_WeightedCache3SUM_Alias_984013d7ba738e5d
import Theorems.hex_82.hex_9d.Thm_ThreeSum_LightSignedCoefficientLayout_meets
import Theorems.hex_31.hex_c9.Thm_ThreeSum_LightSignedCoefficientMatrix_meets
import Definitions.hex_04.hex_19.Def_WeightedCache3SUM_Alias_73246870e6a638ab
import Definitions.hex_9f.hex_e6.Def_WeightedCache3SUM_Alias_098d503c7eb426c7
import Theorems.hex_00.hex_2d.Thm_ThreeSum_LightTernaryDivide_meets
import Theorems.hex_46.hex_ea.Thm_ThreeSum_LightTernaryEnumeration_meets
import Theorems.hex_ac.hex_2a.Thm_ThreeSum_LightTernaryEulerMemo_meets
import Theorems.hex_87.hex_cd.Thm_ThreeSum_LightTernaryEulerRow_meets
import Theorems.hex_09.hex_6f.Thm_ThreeSum_LightTernaryEulerScan_meets
import Theorems.hex_71.hex_a4.Thm_ThreeSum_LightTernaryInversePass_meets
import Theorems.hex_44.hex_d4.Thm_ThreeSum_LightTernaryMetadata_meets
import Theorems.hex_42.hex_50.Thm_ThreeSum_LightTernaryPass_meets
import Theorems.hex_5a.hex_25.Thm_ThreeSum_LightTernaryProduct_meets
import Theorems.hex_ad.hex_e8.Thm_ThreeSum_LightTernaryQueryLookup_meets
import Theorems.hex_4d.hex_ff.Thm_ThreeSum_LightTernaryRankTable_meets
import Theorems.hex_bb.hex_4c.Thm_ThreeSum_LightTernaryRank_meets
import Theorems.hex_53.hex_5f.Thm_ThreeSum_LightTernaryRowSelector_meets
import Theorems.hex_ed.hex_ee.Thm_ThreeSum_LightTernarySignedRow_Procs_meets
import Theorems.hex_64.hex_79.Thm_ThreeSum_ReportingHostRelocation_meets
import Theorems.hex_cf.hex_40.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightCacheEnumeration_meets
import Theorems.hex_79.hex_69.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedBankAssembly_meets
import Theorems.hex_00.hex_fd.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedCost_meets
import Theorems.hex_dd.hex_f3.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedEulerMetadata_meets
import Theorems.hex_86.hex_da.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedGlobalDigitLength_meets
import Theorems.hex_1b.hex_c2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearDigits_meets
import Theorems.hex_bc.hex_b8.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearEnumerationMain_meets
import Theorems.hex_7a.hex_58.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearSourceWords_meets
import Theorems.hex_cf.hex_61.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedNearSource_meets
import Theorems.hex_36.hex_6f.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedPredecessorTable_meets
import Theorems.hex_0e.hex_5a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_LightWeightedPredecessor_meets

set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalGlobalPreludeProof
open Light LightWeightedGlobalGlobalPrelude
open LightExtensionBackendLayout hiding params
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

theorem WeightedCache3SUMRefinement_e1ae71d.ThreeSum.LightWeightedGlobalGlobalPreludeProof.meets {lim : Limits} {M b p K κ n free depth : ℕ} [Fact p.Prime]
    (μ : ℕ→ℤ) (hM : 1<M) (hb : 1<b) (hn : 0<n)
    (hw : (lim.space:ℤ)≤lim.word)
    (hspace : finish free (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) p
      (p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ))) (LightWeightedGlobalDimensions.J M b n (n^κ))≤lim.space)
    (hdepth : depth+15<lim.depth)
    (hScales : ((1000*(n+1):ℕ):ℤ)≤lim.word)
    (hDimensions : (LightWeightedGlobalDimensions.word M b p K n (n^κ):ℤ)≤lim.word)
    (hU : ((n^κ:ℕ):ℤ)≤lim.word) (hκ : (κ:ℤ)≤lim.word) :
    Meets lim (program M b p K κ) 49 depth [n,free] μ (time M b p K κ n free)
      (fun z ν=>∃c<p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ)),
        z=(free:ℤ) ∧
        Irreducible (TernaryExtensionEncoding.monicOfCode (p:=p)
          (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) c) ∧
        Seg ν free (header n (n^κ) (LightWeightedGlobalDimensions.r M n)
          (LightWeightedGlobalDimensions.J M b n (n^κ)) (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) p
          (p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ))) free c) ∧
        Seg ν (params free) (LightScales.values n) ∧
        Menu ν (backend free) (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) p
          (p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ))) (LightWeightedGlobalDimensions.J M b n (n^κ)) c ∧
        Kept μ ν free) := by sorry
