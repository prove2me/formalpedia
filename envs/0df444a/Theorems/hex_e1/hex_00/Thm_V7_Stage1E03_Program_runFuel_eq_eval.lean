-- Prove2me | Theorems.hex_e1.hex_00.Thm_V7_Stage1E03_Program_runFuel_eq_eval
-- name    : V7.Stage1E03.Program.runFuel_eq_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:19:07.048828+00:00
-- url     : https://prove2.me/theorems/e10074e3-2977-418a-8901-6c6a1b263383
-- title:
--   Program: run Fuel eq eval
-- statement:
--   The Program construction uses the run Fuel eq eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Machine.lean#L94-L113
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Machine.lean#L94-L113

import Definitions.hex_86.hex_d9.Def_V7_Proofs_Euclidean
import Definitions.hex_65.hex_f4.Def_O3_Stage10EuclideanGuards
import Definitions.hex_39.hex_0c.Def_V7_Proofs_Stage1E03_Machine
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.e03PropDecidable

theorem V7.Stage1E03.Program.runFuel_eq_eval (oracle : PairOracle d)
    (initial : ℝ → ℝ → CachedPair d → PackedProgram d) (fuel : ℕ)
    (program : Program d fuel)
    (history : List (Observation d)) :
    (programTrial initial).runFuel oracle (fuel + 1)
        ⟨fuel, program⟩ history = some (Program.eval oracle fuel program history) := by sorry
