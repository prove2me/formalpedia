-- Prove2me | Theorems.hex_fc.hex_52.Thm_QEC_Distillation_HH18Parameterized_decodedRetryPoolDyadicRawResourceSlots_card
-- name    : QEC.Distillation.HH18Parameterized.decodedRetryPoolDyadicRawResourceSlots_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T19:03:12.246086+00:00
-- url     : https://prove2.me/theorems/fc52e226-2eb1-4aff-ae75-e018476135d7
-- title:
--   HH18 Parameterized: decoded Retry Pool Dyadic Raw Resource Slots card
-- statement:
--   The actual finite raw resource carrier has exactly one physical-site slot
--   for every derived retry attempt.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/RetryPool/Schedule/DyadicSlack.lean#L138-L142
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/LowOverheadProtocol/Parameterized/RetryPool/Schedule/DyadicSlack.lean#L138-L142

import Definitions.hex_88.hex_04.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Schedule_FirstMoment
import Definitions.hex_bc.hex_1e.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_SuccessResidual
import Definitions.hex_b0.hex_6c.Def_QEC_Distillation_LowOverheadProtocol_Parameterized_RetryPool_Schedule_DyadicSlack
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.HH18Parameterized
open Coding Semantics
open Coding.PauliSymplectic
open Coding.ReedMuller Coding.PuncturedReedMuller
open Semantics.Qubit
open Semantics.FiniteInstrument
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
attribute [local instance] QEC.Distillation.HH18Parameterized.instDecodedRetryPoolDyadicSlackClassicalDecidable

theorem QEC.Distillation.HH18Parameterized.decodedRetryPoolDyadicRawResourceSlots_card
    (stage required m w : Nat) :
    Fintype.card (Fin (decodedRetryPoolDyadicAttempts stage required) × PhysicalSite m w) =
      decodedRetryPoolDyadicAttempts stage required * physicalInputCount m w := by sorry
