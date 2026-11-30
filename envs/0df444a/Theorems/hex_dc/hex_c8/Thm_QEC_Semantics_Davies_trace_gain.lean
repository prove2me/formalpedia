-- Prove2me | Theorems.hex_dc.hex_c8.Thm_QEC_Semantics_Davies_trace_gain
-- name    : QEC.Semantics.Davies.trace_gain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T11:27:31.979205+00:00
-- url     : https://prove2.me/theorems/dcc8a609-018a-4891-8999-b55d5e230fba
-- title:
--   Davies: trace gain
-- statement:
--   The Davies construction uses the trace gain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/Dynamics/Davies/TraceBound.lean#L24-L31
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/Dynamics/Davies/TraceBound.lean#L24-L31

import Definitions.hex_9e.hex_04.Def_QEC_Semantics_Dynamics_FourBlockGenerator
import Definitions.hex_00.hex_83.Def_QEC_Semantics_Dynamics_Davies_TraceBound
set_option autoImplicit false
open QEC QEC.Semantics QEC.Semantics.Davies
open Classical
open scoped BigOperators
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteQuantumSystem V] [Nontrivial V]
variable {κ : Type*} [Fintype κ]

theorem QEC.Semantics.Davies.trace_gain (J : κ → Operator V) (F : Operator V) :
    LinearMap.trace ℂ V (lindbladJumpGain J F) =
      LinearMap.trace ℂ V (squareSum J * F) := by sorry
