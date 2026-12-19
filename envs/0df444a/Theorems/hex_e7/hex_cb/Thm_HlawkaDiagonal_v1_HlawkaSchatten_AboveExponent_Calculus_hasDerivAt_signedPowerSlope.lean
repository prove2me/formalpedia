-- Prove2me | Theorems.hex_e7.hex_cb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_hasDerivAt_signedPowerSlope
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.hasDerivAt_signedPowerSlope
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T01:48:38.861209+00:00
-- url     : https://prove2.me/theorems/e7cbc59f-eace-5b0a-b9d4-8483848e65dd
-- title:
--   Derivative of the signed power slope
-- statement:
--   For p>2 and every real x, including zero, the derivative of y↦|y|^(p-2)*y is (p-1)*|x|^(p-2).
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/SignedPower.lean; Git blob 84e23491ccac69218bfcf1984ca86fb0281b617a; SHA-256 9cde84ab90f3e7bf8947702425a129806184321cf0e08a8810d1cd8343260519. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original mathematical type and complete proof body retained under HlawkaDiagonal_v1. Earlier original signed-power lemmas are imported through their accepted private interfaces; Mathlib definitions reused unchanged. No held dependencies or copied norm/data definitions.

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology ContDiff

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.hasDerivAt_signedPowerSlope {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun y : ℝ => |y| ^ (p - 2) * y)
      ((p - 1) * |x| ^ (p - 2)) x := by sorry
