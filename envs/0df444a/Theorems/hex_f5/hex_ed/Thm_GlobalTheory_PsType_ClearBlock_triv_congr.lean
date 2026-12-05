-- Prove2me | Theorems.hex_f5.hex_ed.Thm_GlobalTheory_PsType_ClearBlock_triv_congr
-- name    : GlobalTheory.PsType.ClearBlock.triv_congr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:22:26.888367+00:00
-- url     : https://prove2.me/theorems/f5ed919d-2733-5b0a-910b-caec83d0e0ed
-- title:
--   Clear Block: triv congr
-- statement:
--   The Clear Block construction uses the triv congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsStripClearingUpperRightPrincipalSeriesCong.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsStripClearingUpperRightPrincipalSeriesCong.lean#L16-L17

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_12.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationDetBlocks
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupInvMemStatement
import Definitions.hex_8d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupMulClosedStatement
import Definitions.hex_3e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsStripClearingUpperRightPrincipalSeriesCong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
open GlobalTheory GlobalTheory.PsType GlobalTheory.PsType.ClearBlock
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PsType.ClearBlock.triv_congr (χ : kˣ →* ℂˣ) {x y : k} (h : valuation k x = valuation k y) : Triv χ x ↔ Triv χ y := by sorry
