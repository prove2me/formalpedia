-- Prove2me | Theorems.hex_ea.hex_16.Thm_PermanentRollout_ReverseAdjoint_appendInstruction_values
-- name    : PermanentRollout.ReverseAdjoint.appendInstruction_values
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:37.133993+00:00
-- url     : https://prove2.me/theorems/ea1672dd-dddf-4b51-b8d4-48715a11ecff
-- title:
--   PermanentRollout.ReverseAdjoint.appendInstruction_values
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
noncomputable section
open scoped BigOperators
open PermanentRollout.ReverseAdjoint

theorem PermanentRollout.ReverseAdjoint.appendInstruction_values {ι : Type*}
    (circuit : FreeAffineCircuit ι)
    (instruction : FreeAffineInstruction ι)
    (hvalid : instruction.referencesBounded circuit.program.length) :
    (appendInstruction circuit instruction hvalid).values =
      circuit.values.push (instruction.eval circuit.values) := by sorry
