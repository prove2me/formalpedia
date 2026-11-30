-- Prove2me | Theorems.hex_e0.hex_a0.Thm_V7_Stage1E03_eval_terminal_eq_source
-- name    : V7.Stage1E03.eval_terminal_eq_source
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:20:52.700701+00:00
-- url     : https://prove2.me/theorems/e0a06574-c899-5730-8510-618c34aab870
-- title:
--   Stage1 E03: eval terminal eq source
-- statement:
--   The Stage1 E03 construction uses the eval terminal eq source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Refinement.lean#L81-L112
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Refinement.lean#L81-L112

import Definitions.hex_37.hex_8a.Def_V7_Proofs_Stage1E03_SourceData
import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.refinementPropDecidable

theorem V7.Stage1E03.eval_terminal_eq_source (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (U : Point d)
    (obsAt : ℕ → Observation d) (history : List (Observation d))
    (guards : List (ObservableGuardCheck d))
    (hobs : obsAt n = inst.oracle.observe
      (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) n).current) :
    Program.eval inst.oracle 1 (terminalProgram eps M n obsAt
      (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M U) n) guards)
      history =
      prependReport history guards (sourceTerminalReport inst eps M n U) := by sorry
