-- Prove2me | Theorems.hex_f0.hex_6d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell13_tetra10
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra10
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-14T23:42:58.631365+00:00
-- url     : https://prove2.me/theorems/f06d2741-5a07-584c-a420-75afe085df8a
-- title:
--   MAIN low-cell 13 tetrahedral certificate tetra10
-- statement:
--   Under the four exact affine nonnegativity hypotheses in the original source tetra10, construct eight nonnegative weights summing to one whose vertex-weighted coordinates are a,b,m. All coefficients and hypotheses are retained verbatim.
-- source:
--   Ezzeri Esa, Hlawka diagonal, source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainGeometryFinal/LowCell13Final.lean; Git blob ab93232ebf134b725f67cdb8d132dfabf511ce62; SHA-256 a4a152a025c76c02ba6c159a106f8c040d860e3653872829b6fefd16446f7b63. Port target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Only module/public-import syntax and namespace adapted. Original closed-cell bounds, vertices and coverage claim retained; twelve original private proof helpers remain local. Selected original private lemma HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra10; mathematical type and proof body unchanged.

import Definitions.hex_81.hex_41.Def_HlawkaDiagonal_v1_MainGeometryFinal_LowCell13_Vertices
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell13.tetra10 (a b m : ℝ)
    (hq0 : 0 ≤ (5000 / 591 : ℝ) * a + (5000 / 591 : ℝ) * b + (5000 / 591 : ℝ) * m + (-5000 / 591 : ℝ))
    (hq1 : 0 ≤ (-36875 / 7683 : ℝ) * a + (-36875 / 7683 : ℝ) * b + (-7325 / 7683 : ℝ) * m + (23282 / 7683 : ℝ))
    (hq2 : 0 ≤ (-10900 / 7683 : ℝ) * a + (-70000 / 7683 : ℝ) * b + (-40450 / 7683 : ℝ) * m + (40450 / 7683 : ℝ))
    (hq3 : 0 ≤ (-1325 / 591 : ℝ) * a + (41875 / 7683 : ℝ) * b + (-1325 / 591 : ℝ) * m + (8951 / 7683 : ℝ))
    : ∃ w : Fin 8 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∑ i, w i * vertices i 0) = a ∧ (∑ i, w i * vertices i 1) = b ∧
      (∑ i, w i * vertices i 2) = m := by sorry
