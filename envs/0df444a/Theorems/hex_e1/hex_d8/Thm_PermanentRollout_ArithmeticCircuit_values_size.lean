-- Prove2me | Theorems.hex_e1.hex_d8.Thm_PermanentRollout_ArithmeticCircuit_values_size
-- name    : PermanentRollout.ArithmeticCircuit.values_size
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:40.650338+00:00
-- url     : https://prove2.me/theorems/e1d88103-9b50-42da-a107-f7c7f04403b2
-- title:
--   PermanentRollout.ArithmeticCircuit.values_size
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | Permanent | external Lean 4.33.1 validation; bundle SHA256 8a836240c656ca1eb46e7ecec147014a94283bee53230c4428d90fa24026d93c

import Mathlib
import Definitions.hex_2b.hex_cd.Def_Permanent
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 100000
open PermanentRollout
open scoped BigOperators
noncomputable section
open PermanentRollout.ArithmeticCircuit

theorem PermanentRollout.ArithmeticCircuit.values_size {ι : Type} (circuit : ArithmeticCircuit ι) :
    circuit.values.size = circuit.program.length := by sorry
