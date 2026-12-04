-- Prove2me | Theorems.hex_db.hex_c6.Thm_P2M_GlobalTheory_Chain_ParOfNodeGap_num_bound__03598489e403
-- name    : P2M_GlobalTheory_Chain_ParOfNodeGap_num_bound__03598489e403
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:55:26.675071+00:00
-- url     : https://prove2.me/theorems/dbc67657-bb8d-5bbe-a4a9-95ce0e39eebd
-- title:
--   P2 M Global Theory Chain Par Of Node Gap num bound  03598489e403: P2 M Global Theory Chain Par Of Node Gap num bound  03598489e403
-- statement:
--   The P2 M Global Theory Chain Par Of Node Gap num bound  03598489e403 construction uses the P2 M Global Theory Chain Par Of Node Gap num bound  03598489e403 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParOfNodeGap.lean#L35-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ChainParOfNodeGap.lean#L35-L60

import Mathlib
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_b1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianParamOppositeSignEntriesDistGeGap
import Definitions.hex_13.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParIffStepGap
import Definitions.hex_a8.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainParOfNodeGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR.Links Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.WeilSignShift (NcGapGt NcGapGe minSig lamS lamT StepGap)
open GlobalTheory.Chain.ItPairCompare GlobalTheory.Chain.ParOfSizes
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.ParOfNodeGap

theorem P2M_GlobalTheory_Chain_ParOfNodeGap_num_bound__03598489e403 {n q m N : ℕ} (hq : q ≤ m) (hn : n ≤ N) (hm : 2 ≤ m) (hN : 3 * m ^ 2 ≤ N) :
    120 * (n : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 2) ≤ 4 * (N : ℝ) ^ 3 := by sorry

alias «GlobalTheory».«Chain».«ParOfNodeGap».«num_bound'» := P2M_GlobalTheory_Chain_ParOfNodeGap_num_bound__03598489e403
