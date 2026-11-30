-- Prove2me | Theorems.hex_ea.hex_ed.Thm_SYK_CLT_Setting_neg_log_Y_le_log_meanZ
-- name    : SYK.CLT.Setting.neg_log_Y_le_log_meanZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:49.997992+00:00
-- url     : https://prove2.me/theorems/eaed79fb-fd02-5a1a-8874-99cd6422229e
-- title:
--   Setting: neg log Y le log mean Z
-- statement:
--   Pointwise input for the small-event estimate in `thm:free-energy-clt`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L246-L249
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L246-L249

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
open SYK SYK.CLT
attribute [instance] Setting.fintype Setting.decidableEq Setting.nonempty
open SYK.CLT.Setting
variable {q : ℕ} (S : Setting q)

theorem SYK.CLT.Setting.neg_log_Y_le_log_meanZ (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q) :
    -Real.log (S.Y β n g) ≤ Real.log (S.meanZ β n) := by sorry
