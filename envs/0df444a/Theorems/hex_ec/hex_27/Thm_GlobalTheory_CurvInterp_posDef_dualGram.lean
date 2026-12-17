-- Prove2me | Theorems.hex_ec.hex_27.Thm_GlobalTheory_CurvInterp_posDef_dualGram
-- name    : GlobalTheory.CurvInterp.posDef_dualGram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:17:23.354578+00:00
-- url     : https://prove2.me/theorems/ec2739d7-8ec2-541a-8c39-b0ee3e1f42b2
-- title:
--   Curv Interp: pos Def dual Gram
-- statement:
--   The Curv Interp construction uses the pos Def dual Gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L36-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormBoundConnectionTransfer.lean#L36-L37

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CurvInterp.posDef_dualGram {M : Matrix n n ℂ} (hM : M.PosDef) : (dualGram M).PosDef := by sorry
