-- Prove2me | Theorems.hex_e9.hex_bb.Thm_GlobalTheory_QTw_QPinU_of
-- name    : GlobalTheory.QTw.QPinU.of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:48:34.87212+00:00
-- url     : https://prove2.me/theorems/e9bbe399-019c-5331-af2f-6b3cd472592c
-- title:
--   QPin U: of
-- statement:
--   The QPin U construction uses the of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RescOne.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RescOne.lean#L21-L22

import Mathlib
import Definitions.hex_28.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_XiEqXiOffMul
import Definitions.hex_bd.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RescOne
import Theorems.hex_01.hex_b5.Thm_GlobalTheory_QTw_QPinS_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions GlobalTheory.SeeSaw GlobalTheory.QPl
open GlobalTheory GlobalTheory.QTw
variable {D : D7} {c : Comm D} {t : Tup c}

theorem GlobalTheory.QTw.QPinU.of {v : VCom c} {w : VTup t} (h : QPin v w) : QPinU v w := by sorry
