-- Prove2me | Theorems.hex_ed.hex_83.Thm_Kissing4Arithmetic_evaluate_symmetric_blocks_0_through_3
-- name    : Kissing4Arithmetic.evaluate_symmetric_blocks_0_through_3
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T22:06:48.886602+00:00
-- url     : https://prove2.me/theorems/ed838ccb-2b60-53a1-b2aa-c97802263f08
-- title:
--   Exact evaluation of four-dimensional symmetric kernel blocks 0–3
-- statement:
--   For degrees 0 through 3, evaluating each sparse integer table on three real inner products gives 12884901888 times its symmetric rational three-point kernel block.
-- source:
--   Exact expansion of the F blocks and margin in Zarco’s degree-14 four-dimensional rational certificate (https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json), with the symmetric three-point normalization of Bachoc and Vallentin (https://arxiv.org/abs/math/0608426).

import Definitions.hex_96.hex_5a.Def_KissingNumberFourSymmetricTerms

theorem Kissing4Arithmetic.evaluate_symmetric_blocks_0_through_3 (u v t : ℝ) :
    (Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms0 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 0) u v t)
    ∧ (Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms1 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 1) u v t)
    ∧ (Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms2 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 2) u v t)
    ∧ (Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms3 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 3) u v t) := by sorry
