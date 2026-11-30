-- Prove2me | Theorems.hex_e6.hex_5f.Thm_GlobalTheory_FrameModel_coe_embVal
-- name    : GlobalTheory.FrameModel.coe_embVal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:56:31.445738+00:00
-- url     : https://prove2.me/theorems/e65f5852-69d8-4af6-90de-ae8e3bd97efb
-- title:
--   Frame Model: coe emb Val
-- statement:
--   The Frame Model construction uses the coe emb Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanValuationSubringIff.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanValuationSubringIff.lean#L17-L18

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]

theorem GlobalTheory.FrameModel.coe_embVal (hv : v.Integers O) {Λ : Type} [CommRing Λ] (α : Λ) (σ : Λ →+* O) :
    (embVal v hv α σ : C) = algebraMap O C (σ α) := by sorry
