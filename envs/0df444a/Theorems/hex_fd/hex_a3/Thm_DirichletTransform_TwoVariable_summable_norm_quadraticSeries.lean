-- Prove2me | Theorems.hex_fd.hex_a3.Thm_DirichletTransform_TwoVariable_summable_norm_quadraticSeries
-- name    : DirichletTransform.TwoVariable.summable_norm_quadraticSeries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:59.678068+00:00
-- url     : https://prove2.me/theorems/fda36428-3f23-4801-96d9-7289375de401
-- title:
--   Two Variable: summable norm quadratic Series
-- statement:
--   Absolute convergence on a small disk, sufficient for analytic continuation.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSeries.lean#L149-L175
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSeries.lean#L149-L175

module
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Bounds
public import Definitions.hex_92.hex_48.Def_Carlson_TwoVariable_QuadraticSeries
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.summable_norm_quadraticSeries (a c w : ℂ) (hc : 1 / 2 ≤ c.re)
    (hw : 4 * (‖a‖ + 1) * ‖w‖ < 1 / 2) :
    Summable fun mk : ℕ × ℕ =>
      ‖quadraticSeriesCoeff a c mk.1 mk.2 * w ^ (2 * (mk.1 + mk.2))‖ := by sorry
