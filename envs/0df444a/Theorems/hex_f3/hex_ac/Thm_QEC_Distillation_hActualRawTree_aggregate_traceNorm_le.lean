-- Prove2me | Theorems.hex_f3.hex_ac.Thm_QEC_Distillation_hActualRawTree_aggregate_traceNorm_le
-- name    : QEC.Distillation.hActualRawTree_aggregate_traceNorm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T21:32:25.348185+00:00
-- url     : https://prove2.me/theorems/f3acb7a4-09f1-4300-9daa-5f633ce3a991
-- title:
--   Distillation: h Actual Raw Tree aggregate trace Norm le
-- statement:
--   The actual unconditioned H retry aggregate changes by at most one H
--   resource trace distance per order-eight phase site.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L3919-L3932
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L3919-L3932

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
open AdaptiveIdealClifford PhaseInjection

theorem QEC.Distillation.hActualRawTree_aggregate_traceNorm_le
    (h : DensityOperator QubitSpace) (target : ZMod 8)
    (blocks : Nat) (rho : DensityOperator QubitSpace) :
    traceNorm
      (rawAggregate (hActualRawTree h target blocks rho) -
        rawAggregate (hActualRawTree hMagicState target blocks rho)) ≤
      (8 * blocks : Real) * traceNorm (h.toOperator - hMagicState.toOperator) := by sorry
