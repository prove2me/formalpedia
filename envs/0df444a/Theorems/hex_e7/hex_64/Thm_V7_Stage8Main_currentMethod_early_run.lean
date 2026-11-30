-- Prove2me | Theorems.hex_e7.hex_64.Thm_V7_Stage8Main_currentMethod_early_run
-- name    : V7.Stage8Main.currentMethod_early_run
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:26:05.656954+00:00
-- url     : https://prove2.me/theorems/e764315f-5317-557f-8af2-b1d08ad2a03d
-- title:
--   Stage8 Main: current Method early run
-- statement:
--   The Stage8 Main construction uses the current Method early run property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/AnchorSplice.lean#L22-L30
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/AnchorSplice.lean#L22-L30

import Definitions.hex_cc.hex_86.Def_V7_Proofs_Stage8Main_Refinement
import Definitions.hex_af.hex_df.Def_V7_Proofs_Anchor
import Definitions.hex_2c.hex_f2.Def_V7_Proofs_Stage8Main_AnchorSplice
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.currentMethod_early_run (oracle : PairOracle d) (input : MethodInput d)
    (hp : 1 < input.p) (heps : 0 < input.eps) (hM0 : 0 < input.M0)
    (hsmall : lpNorm (conjugateExponent input.p)
      (oracle.gradient input.x0) ≤ input.eps) :
    (currentMethod d).run oracle input.toO3 2 =
      some { returned := input.x0, queries := [oracle.observe input.x0] } := by sorry
