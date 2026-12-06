-- Prove2me | Theorems.hex_ed.hex_6b.Thm_P2M_GlobalTheory_QLog_ChartMul_ev__inR_841c8ff98ddb
-- name    : P2M_GlobalTheory_QLog_ChartMul_ev__inR_841c8ff98ddb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:22.108699+00:00
-- url     : https://prove2.me/theorems/ed6b949f-23d7-5f1f-8ccb-e2b4e1417ba4
-- title:
--   P2 M Global Theory QLog Chart Mul ev  in R 841c8ff98ddb: P2 M Global Theory QLog Chart Mul ev  in R 841c8ff98ddb
-- statement:
--   The P2 M Global Theory QLog Chart Mul ev  in R 841c8ff98ddb construction uses the P2 M Global Theory QLog Chart Mul ev  in R 841c8ff98ddb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalChartNatMultipleEvalProperties.lean#L69-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalChartNatMultipleEvalProperties.lean#L69-L92

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Definitions.hex_b4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteOfFiniteProjectiveAlgebraStatement
import Definitions.hex_44.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalChartNatMultipleEvalProperties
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
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.ChartMul
variable {p : ℕ} {O : Type} [CommRing O] {G : PDivGroup p O} {d : ℕ}
variable [IsAdicComplete (Ideal.span {(p : O)}) O]

theorem P2M_GlobalTheory_QLog_ChartMul_ev__inR_841c8ff98ddb (c : QLog.Chart G d) (n : ℕ) (f : MvPowerSeries (Fin d) O) :
    c.ev₂ n (inR f) = 1 ⊗ₜ[O] c.ev n f := by sorry

alias «GlobalTheory».«QLog».«ChartMul».«ev₂_inR» := P2M_GlobalTheory_QLog_ChartMul_ev__inR_841c8ff98ddb
