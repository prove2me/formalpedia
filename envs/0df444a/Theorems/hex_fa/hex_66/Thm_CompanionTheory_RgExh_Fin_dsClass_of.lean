-- Prove2me | Theorems.hex_fa.hex_66.Thm_CompanionTheory_RgExh_Fin_dsClass_of
-- name    : CompanionTheory.RgExh.Fin.dsClass_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:34:04.070768+00:00
-- url     : https://prove2.me/theorems/fa662eab-c499-5ce6-8554-e75ece45df4f
-- title:
--   Fin: ds Class of
-- statement:
--   The Fin construction uses the ds Class of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/SimpleDistinctness/ClassLit.lean#L6-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/SimpleDistinctness/ClassLit.lean#L6-L20

import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
import Definitions.hex_f6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiscreteSeriesDetSqrtCoverOfUnitaryClassificatioStatement
import Definitions.hex_ce.hex_8f.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ClassLit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Fin

theorem CompanionTheory.RgExh.Fin.dsClass_of (hX : GlobalTheory.Dec.DSExhaust) : GlobalTheory.DSId.DSClass := by sorry
