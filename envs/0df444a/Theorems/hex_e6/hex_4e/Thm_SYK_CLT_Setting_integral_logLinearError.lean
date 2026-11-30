-- Prove2me | Theorems.hex_e6.hex_4e.Thm_SYK_CLT_Setting_integral_logLinearError
-- name    : SYK.CLT.Setting.integral_logLinearError
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:03:05.926917+00:00
-- url     : https://prove2.me/theorems/e64ef14b-6e9b-5b41-96b9-68f7d88e72e5
-- title:
--   Setting: integral log Linear Error
-- statement:
--   The Setting construction uses the integral log Linear Error property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Taylor.lean#L72-L88
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Log/Taylor.lean#L72-L88

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK SYK.CLT

theorem SYK.CLT.Setting.integral_logLinearError {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    (∫ g, S.logLinearError β n g ∂standardGaussianMeasure (S.N n) q) =
      -(∫ g, Real.log (S.Y β n g) ∂standardGaussianMeasure (S.N n) q) := by sorry
