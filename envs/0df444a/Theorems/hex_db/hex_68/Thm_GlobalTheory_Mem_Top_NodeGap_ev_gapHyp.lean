-- Prove2me | Theorems.hex_db.hex_68.Thm_GlobalTheory_Mem_Top_NodeGap_ev_gapHyp
-- name    : GlobalTheory.Mem.Top.NodeGap.ev_gapHyp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:27:45.136806+00:00
-- url     : https://prove2.me/theorems/db68c13c-7270-5361-b0d9-6c5831de2ab6
-- title:
--   Node Gap: ev gap Hyp
-- statement:
--   The Node Gap construction uses the ev gap Hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GapHypOfNodes.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GapHypOfNodes.lean#L38-L42

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_f2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNodeGapGeRankPow
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GapHypOfNodes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.Mem GlobalTheory.Mem.Top
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.NodeGap

theorem GlobalTheory.Mem.Top.NodeGap.ev_gapHyp : Ev fun K => ∀ X : Stages, K.Over X.B.toPre → Formalism.L2.SG.ConcreteSettingExists.GapHyp X.toD7 := by sorry
