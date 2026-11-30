-- Prove2me | Theorems.hex_ff.hex_c9.Thm_V7_Stage4AboveTwo_mixedVectorResidual_lower
-- name    : V7.Stage4AboveTwo.mixedVectorResidual_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:25:14.825099+00:00
-- url     : https://prove2.me/theorems/ffc99d66-0e6d-5f20-9dd6-83612cefa764
-- title:
--   Stage4 Above Two: mixed Vector Residual lower
-- statement:
--   The Stage4 Above Two construction uses the mixed Vector Residual lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwo/PrimalResidual.lean#L168-L181
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwo/PrimalResidual.lean#L168-L181

import Definitions.hex_2d.hex_d3.Def_V7_Proofs_Stage4AboveTwo_Identity
import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
set_option autoImplicit true
open V7 V7.Stage4AboveTwo

theorem V7.Stage4AboveTwo.mixedVectorResidual_lower {p u d : ℝ} (hp : 2 < p)
    (hu : 0 < u) (hd : 0 ≤ d) (a b : Point m) :
    u / 2 * (lpNorm (conjugateExponent p) a) ^ (2 : ℕ) +
        aboveUniformConstant p * (lpNorm p b) ^ p + d * pairing a b ≥
      -(aboveErrorConstant p * (d ^ (2 : ℕ) / u) ^ (aboveErrorPower p)) := by sorry
