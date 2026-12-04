-- Prove2me | Theorems.hex_ef.hex_d5.Thm_GlobalTheory_T_riemannianHaarGauge_exists_pos_unique
-- name    : GlobalTheory.T.riemannianHaarGauge_exists_pos_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:04:56.342471+00:00
-- url     : https://prove2.me/theorems/efd5427c-7957-5820-be0c-3e8025beb7c3
-- title:
--   T: riemannian Haar Gauge exists pos unique
-- statement:
--   The T construction uses the riemannian Haar Gauge exists pos unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RiemannianHaarGaugeExistsPosUniqueStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RiemannianHaarGaugeExistsPosUniqueStatement.lean#L6-L7

import Mathlib
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.riemannianHaarGauge_exists_pos_unique : ∀ (n : ℕ) (ε : Fin n → Bool), ∃ c : ℝ, 0 < c ∧ IsGauge ε c ∧ ∀ c', IsGauge ε c' → c' = c := by sorry
