-- Prove2me | Theorems.hex_f5.hex_0e.Thm_P2M_GlobalTheory_RemoveBlock_mem_shift__04d318d6e506
-- name    : P2M_GlobalTheory_RemoveBlock_mem_shift__04d318d6e506
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:24:22.643987+00:00
-- url     : https://prove2.me/theorems/f50eef98-94fc-5e66-95f0-10efa8240517
-- title:
--   P2 M Global Theory Remove Block mem shift  04d318d6e506: P2 M Global Theory Remove Block mem shift  04d318d6e506
-- statement:
--   The P2 M Global Theory Remove Block mem shift  04d318d6e506 construction uses the P2 M Global Theory Remove Block mem shift  04d318d6e506 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsRemoveBlockArrow.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsRemoveBlockArrow.lean#L13-L14

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC

theorem P2M_GlobalTheory_RemoveBlock_mem_shift__04d318d6e506 {h : ℚ} {S : SPar} {x : ℚ × Bool} : x ∈ S → (x.1 + h, x.2) ∈ shift h S := by sorry

alias «GlobalTheory».«RemoveBlock».«mem_shift'» := P2M_GlobalTheory_RemoveBlock_mem_shift__04d318d6e506
