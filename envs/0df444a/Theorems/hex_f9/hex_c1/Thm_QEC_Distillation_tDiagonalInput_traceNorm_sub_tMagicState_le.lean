-- Prove2me | Theorems.hex_f9.hex_c1.Thm_QEC_Distillation_tDiagonalInput_traceNorm_sub_tMagicState_le
-- name    : QEC.Distillation.tDiagonalInput_traceNorm_sub_tMagicState_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T21:31:32.139861+00:00
-- url     : https://prove2.me/theorems/f9c1c0de-c25f-455c-bd72-001469e4c156
-- title:
--   Distillation: t Diagonal Input trace Norm sub t Magic State le
-- statement:
--   The Distillation construction uses the t Diagonal Input trace Norm sub t Magic State le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L264-L297
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L264-L297

import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise

theorem QEC.Distillation.tDiagonalInput_traceNorm_sub_tMagicState_le
    (epsilon : Real) (hzero : 0 <= epsilon) (hone : epsilon <= 1) :
    traceNorm
      ((BK05T.tDiagonalInput epsilon hzero hone).toOperator -
        tMagicState.toOperator) <= 2 * epsilon := by sorry
