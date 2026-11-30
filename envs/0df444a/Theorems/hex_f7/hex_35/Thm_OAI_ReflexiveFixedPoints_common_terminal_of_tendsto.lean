-- Prove2me | Theorems.hex_f7.hex_35.Thm_OAI_ReflexiveFixedPoints_common_terminal_of_tendsto
-- name    : OAI.ReflexiveFixedPoints.common_terminal_of_tendsto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T16:40:22.198819+00:00
-- url     : https://prove2.me/theorems/f735fe94-4a96-490d-83fc-c6df5c2902ac
-- title:
--   Choosing one index where finitely many limits are nearly attained
-- statement:
--   Let $I$ be finite and $l$ a nontrivial filter on $J$. Let $e_i>0$, $a_i\ge1-e_i$, $g_i(j)\to a_i$ along $l$ for each $i$, $D(j)\to0$ along $l$, and $M>0$. Then there is $j$ with
--   $$
--   g_i(j)\ge1-2e_i\ \ (\forall i),\qquad D(j)\le M .
--   $$
--
--   This chooses one terminal point that works for all detectors of a finite truncation.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/Nonexpansive/CommonTerminal.lean#L25-L45

import Mathlib
import Definitions.hex_8c.hex_d5.Def_ReflexiveFixedPoints
import Definitions.hex_dc.hex_af.Def_OAI_Analysis_Nonexpansive_Model
import Definitions.hex_17.hex_72.Def_OAI_Analysis_Nonexpansive_Basic
import Definitions.hex_af.hex_35.Def_OAI_Analysis_Nonexpansive_WeakCompactness
import Definitions.hex_cd.hex_7a.Def_OAI_Analysis_Nonexpansive_ScalarNormalization
import Definitions.hex_ec.hex_c9.Def_OAI_Analysis_Nonexpansive_WeakMetric
import Definitions.hex_8c.hex_09.Def_OAI_Analysis_Nonexpansive_OrderedTree
import Definitions.hex_22.hex_f4.Def_OAI_Analysis_Nonexpansive_WeightedTree
import Definitions.hex_16.hex_83.Def_OAI_Analysis_Nonexpansive_TreeEvaluation
import Definitions.hex_af.hex_b2.Def_OAI_Analysis_Nonexpansive_TreeFrontier
import Definitions.hex_87.hex_28.Def_OAI_Analysis_Nonexpansive_PredictionCompact
import Definitions.hex_6b.hex_76.Def_OAI_Analysis_Nonexpansive_PredictionOutputs
import Definitions.hex_98.hex_c6.Def_OAI_Analysis_Nonexpansive_PrefixPredictionOutputs
import Definitions.hex_2b.hex_ac.Def_OAI_Analysis_Nonexpansive_TreeBudget
import Definitions.hex_87.hex_7f.Def_OAI_Analysis_Nonexpansive_Resolvents
import Definitions.hex_f6.hex_d6.Def_OAI_Analysis_Nonexpansive_GeneratedMaps
import Definitions.hex_61.hex_9b.Def_OAI_Analysis_Nonexpansive_TailMaps
import Definitions.hex_63.hex_8d.Def_OAI_Analysis_Nonexpansive_CandidateRecords
import Definitions.hex_2b.hex_6d.Def_OAI_Analysis_Nonexpansive_Diametral
import Definitions.hex_21.hex_6a.Def_OAI_Analysis_Nonexpansive_CompactDetector
import Definitions.hex_3b.hex_a6.Def_OAI_Analysis_Nonexpansive_CandidateThreshold
import Definitions.hex_44.hex_94.Def_OAI_Analysis_Nonexpansive_CandidatePreparation
import Definitions.hex_04.hex_d0.Def_OAI_Analysis_Nonexpansive_SequentialHistory
import Definitions.hex_7a.hex_b5.Def_OAI_Analysis_Nonexpansive_AdaptiveRun
import Definitions.hex_fc.hex_b8.Def_OAI_Analysis_Nonexpansive_AdaptiveConvexPrefix
import Definitions.hex_1a.hex_d6.Def_OAI_Analysis_Nonexpansive_AdaptiveSelection
import Definitions.hex_aa.hex_91.Def_OAI_Analysis_Nonexpansive_AdaptiveParentReturn
import Definitions.hex_b9.hex_29.Def_OAI_Analysis_Nonexpansive_WeakSelfMap
import Definitions.hex_fa.hex_5d.Def_OAI_Analysis_Nonexpansive_PointwiseWeakApproximation
import Definitions.hex_31.hex_91.Def_OAI_Analysis_Nonexpansive_CompactMapSemigroup
import Definitions.hex_f6.hex_65.Def_OAI_Analysis_Nonexpansive_TailMapSemigroup
import Definitions.hex_56.hex_b0.Def_OAI_Analysis_Nonexpansive_WeakNestedConvexHull
import Definitions.hex_b0.hex_80.Def_OAI_Analysis_Nonexpansive_Anchor
import Definitions.hex_f6.hex_9f.Def_OAI_Analysis_Nonexpansive_AnchorAdaptiveSelection
import Definitions.hex_6e.hex_64.Def_OAI_Analysis_Nonexpansive_CandidateSelection
import Definitions.hex_35.hex_db.Def_OAI_Analysis_Nonexpansive_OrderedGroupConcat
import Definitions.hex_ea.hex_a9.Def_OAI_Analysis_Nonexpansive_FrontierFromGroups
import Definitions.hex_e2.hex_c0.Def_OAI_Analysis_Nonexpansive_CandidateLevel
import Definitions.hex_7a.hex_b9.Def_OAI_Analysis_Nonexpansive_FrontierTower
import Definitions.hex_02.hex_a7.Def_OAI_Analysis_Nonexpansive_TerminalSequence
import Definitions.hex_8d.hex_ad.Def_OAI_Analysis_Nonexpansive_CandidateStages
import Definitions.hex_20.hex_17.Def_OAI_Analysis_Nonexpansive_GlobalCandidateOrdinals
import Definitions.hex_a7.hex_4e.Def_OAI_Analysis_Nonexpansive_CandidateLabels
import Definitions.hex_8a.hex_a5.Def_OAI_Analysis_Nonexpansive_ParentReturnHistory
import Definitions.hex_54.hex_44.Def_OAI_Analysis_Nonexpansive_FinitePrefixEmbedding
import Definitions.hex_18.hex_f2.Def_OAI_Analysis_Nonexpansive_ListRunPrefix
import Definitions.hex_6e.hex_a7.Def_OAI_Analysis_Nonexpansive_CandidateLevelHistory
import Definitions.hex_72.hex_c4.Def_OAI_Analysis_Nonexpansive_CandidateLedger
import Definitions.hex_17.hex_d2.Def_OAI_Analysis_Nonexpansive_CandidateLedgerJoin
import Definitions.hex_44.hex_c8.Def_OAI_Analysis_Nonexpansive_PrefixPredictionReindex
import Definitions.hex_1c.hex_1e.Def_OAI_Analysis_Nonexpansive_PredictionCutoff
import Definitions.hex_d2.hex_17.Def_OAI_Analysis_Nonexpansive_SubtreeEvaluation
import Definitions.hex_b8.hex_bb.Def_OAI_Analysis_Nonexpansive_SubtreeErrors
import Definitions.hex_df.hex_e1.Def_OAI_Analysis_Nonexpansive_BlockBefore
import Definitions.hex_bf.hex_d3.Def_OAI_Analysis_Nonexpansive_SwitchingStates
import Definitions.hex_34.hex_2b.Def_OAI_Analysis_Nonexpansive_OrderedTreeIntervals
import Definitions.hex_95.hex_05.Def_OAI_Analysis_Nonexpansive_SwitchingBlocks
import Definitions.hex_9a.hex_46.Def_OAI_Analysis_Nonexpansive_TransmittedSubtreeErrors
import Definitions.hex_2a.hex_40.Def_OAI_Analysis_Nonexpansive_BlockEstimates
import Definitions.hex_a8.hex_b1.Def_OAI_Analysis_Nonexpansive_LedgerPredictionLimits
import Definitions.hex_b9.hex_b3.Def_OAI_Analysis_Nonexpansive_CandidatePredictions
import Definitions.hex_ed.hex_01.Def_OAI_Analysis_Nonexpansive_CandidateAncestors
import Definitions.hex_cb.hex_38.Def_OAI_Analysis_Nonexpansive_CandidateDetectors
import Definitions.hex_c5.hex_e0.Def_OAI_Analysis_Nonexpansive_TreeTolerance
import Definitions.hex_76.hex_89.Def_OAI_Analysis_Nonexpansive_CandidateTolerance
import Definitions.hex_85.hex_28.Def_OAI_Analysis_Nonexpansive_CandidateTreeTolerance
import Definitions.hex_bb.hex_fd.Def_OAI_Analysis_Nonexpansive_SwitchingTreeData
import Definitions.hex_bd.hex_40.Def_OAI_Analysis_Nonexpansive_TreeProducer
import Definitions.hex_d3.hex_83.Def_OAI_Analysis_Nonexpansive_WeightedDeficit
import Definitions.hex_9a.hex_93.Def_OAI_Analysis_Nonexpansive_FiniteWitness

open OAI OAI.ReflexiveFixedPoints
open Filter
open scoped Topology

theorem OAI.ReflexiveFixedPoints.common_terminal_of_tendsto
    {I J : Type*} [Finite I] {l : Filter J} [NeBot l]
    (e a : I → ℝ) (g : I → J → ℝ) (D : J → ℝ) (M : ℝ)
    (he : ∀ i, 0 < e i)
    (ha : ∀ i, 1 - e i ≤ a i)
    (hg : ∀ i, Tendsto (g i) l (𝓝 (a i)))
    (hD : Tendsto D l (𝓝 0)) (hM : 0 < M) :
    ∃ j, (∀ i, 1 - 2 * e i ≤ g i j) ∧ D j ≤ M := by sorry
