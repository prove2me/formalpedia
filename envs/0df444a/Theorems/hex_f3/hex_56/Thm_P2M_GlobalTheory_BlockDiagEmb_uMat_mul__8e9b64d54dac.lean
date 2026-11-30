-- Prove2me | Theorems.hex_f3.hex_56.Thm_P2M_GlobalTheory_BlockDiagEmb_uMat_mul__8e9b64d54dac
-- name    : P2M_GlobalTheory_BlockDiagEmb_uMat_mul__8e9b64d54dac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:05:17.806591+00:00
-- url     : https://prove2.me/theorems/f3562e99-d05d-51ce-a02d-0c2c113a71ba
-- title:
--   P2 M Global Theory Block Diag Emb u Mat mul  8e9b64d54dac: P2 M Global Theory Block Diag Emb u Mat mul  8e9b64d54dac
-- statement:
--   The P2 M Global Theory Block Diag Emb u Mat mul  8e9b64d54dac construction uses the P2 M Global Theory Block Diag Emb u Mat mul  8e9b64d54dac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBlockDiagUnitaryProductHom.lean#L82-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBlockDiagUnitaryProductHom.lean#L82-L82

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_e2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBlockDiagUnitaryProductHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.BlockDiagEmb

theorem P2M_GlobalTheory_BlockDiagEmb_uMat_mul__8e9b64d54dac {n : ℕ} {ε : Fin n → Bool} (g h : Formalism.REAL.UJ ε) : uMat (g * h) = uMat g * uMat h := by sorry

alias «GlobalTheory».«BlockDiagEmb».«uMat_mul'» := P2M_GlobalTheory_BlockDiagEmb_uMat_mul__8e9b64d54dac
