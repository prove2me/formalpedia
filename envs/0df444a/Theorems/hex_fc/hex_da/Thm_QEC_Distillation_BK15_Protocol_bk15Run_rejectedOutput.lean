-- Prove2me | Theorems.hex_fc.hex_da.Thm_QEC_Distillation_BK15_Protocol_bk15Run_rejectedOutput
-- name    : QEC.Distillation.BK15.Protocol.bk15Run_rejectedOutput
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T02:07:00.442471+00:00
-- url     : https://prove2.me/theorems/fcda4da4-52f9-42a0-9da5-732cc93cc260
-- title:
--   Protocol: bk15 Run rejected Output
-- statement:
--   The Protocol construction uses the bk15 Run rejected Output property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/FifteenQubitH/Protocol.lean#L2404-L2409
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/FifteenQubitH/Protocol.lean#L2404-L2409

import Definitions.hex_d9.hex_a5.Def_QEC_Coding_Stabilizer_JointMeasurement
import Definitions.hex_6d.hex_9f.Def_QEC_Distillation_FifteenQubitH_NoisyInput
import Definitions.hex_55.hex_67.Def_QEC_Distillation_Triorthogonal_CSS
import Definitions.hex_a8.hex_f9.Def_QEC_Distillation_FifteenQubitH_Protocol
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK15
open QEC.Distillation.BK15.Protocol
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open NoisyInput
open scoped BigOperators TensorProduct
attribute [local instance 100] Fintype.ofFinite

theorem QEC.Distillation.BK15.Protocol.bk15Run_rejectedOutput (epsilon : BK15Epsilon)
    (hpositive : 0 < epsilon.epsilon) :
    (bk15Run epsilon hpositive).rejectedOutput =
      qubitEndpointConditional epsilon .rejected
        (rejected_endpointWeight_pos epsilon hpositive) := by sorry

attribute [defeq] QEC.Distillation.BK15.Protocol.bk15Run_rejectedOutput
