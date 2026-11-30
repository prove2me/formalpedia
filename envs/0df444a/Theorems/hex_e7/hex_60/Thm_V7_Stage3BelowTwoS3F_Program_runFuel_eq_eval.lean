-- Prove2me | Theorems.hex_e7.hex_60.Thm_V7_Stage3BelowTwoS3F_Program_runFuel_eq_eval
-- name    : V7.Stage3BelowTwoS3F.Program.runFuel_eq_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:57:38.112709+00:00
-- url     : https://prove2.me/theorems/e7608542-7989-4af8-a78b-aa86fd4fdd0c
-- title:
--   Program: run Fuel eq eval
-- statement:
--   The Program construction uses the run Fuel eq eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Machine.lean#L58-L73
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Machine.lean#L58-L73

import Definitions.hex_7f.hex_7f.Def_V7_Proofs_Stage3BelowTwoS3F_DualTrajectory
import Definitions.hex_c6.hex_89.Def_V7_Proofs_Stage3BelowTwoS3F_Machine
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage3BelowTwoS3F.machinePropDecidable

theorem V7.Stage3BelowTwoS3F.Program.runFuel_eq_eval (oracle : PairOracle d)
    (initial : ℝ → ℝ → CachedPair d → PackedProgram d) (fuel : ℕ)
    (program : Program d fuel) (history : List (Observation d)) :
    (programTrial initial).runFuel oracle (fuel + 1) ⟨fuel, program⟩ history =
      some (Program.eval oracle fuel program history) := by sorry
