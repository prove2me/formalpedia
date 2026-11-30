-- Prove2me | Theorems.hex_e3.hex_22.Thm_CompanionTheory_D_gk_RF_averaging_of_fundamental_domain
-- name    : CompanionTheory.D.gk.RF.averaging_of_fundamental_domain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:32:15.374043+00:00
-- url     : https://prove2.me/theorems/e322edd4-8d51-59f0-b28c-678f3c59ac81
-- title:
--   RF: averaging of fundamental domain
-- statement:
--   The RF construction uses the averaging of fundamental domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/ParabolicSubgroupDecomposition.lean#L76-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/FundamentalDomainCusps/ParabolicSubgroupDecomposition.lean#L76-L120

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_6b.hex_a7.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ParabolicSubgroupDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set
open scoped ENNReal Pointwise
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF

theorem CompanionTheory.D.gk.RF.averaging_of_fundamental_domain : FundIn → Avg := by sorry
