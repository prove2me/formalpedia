-- Prove2me | Theorems.hex_e6.hex_ae.Thm_GlobalTheory_UPel_HT_Datum_actQ_mem_algO
-- name    : GlobalTheory.UPel.HT.Datum.actQ_mem_algO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T23:04:14.820895+00:00
-- url     : https://prove2.me/theorems/e6aeeef7-1701-4006-82d5-44ce958c885b
-- title:
--   Datum: act Q mem alg O
-- statement:
--   The Datum construction uses the act Q mem alg O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerAlgO.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerAlgO.lean#L11-L11

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)

theorem GlobalTheory.UPel.HT.Datum.actQ_mem_algO (b : D.O) : D.actQ b ∈ D.algO := by sorry
