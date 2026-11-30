-- Prove2me | Theorems.hex_ea.hex_04.Thm_DirichletTransform_TwoVariable_norm_quadraticSeriesCoeff_le
-- name    : DirichletTransform.TwoVariable.norm_quadraticSeriesCoeff_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:08:02.268708+00:00
-- url     : https://prove2.me/theorems/ea0457fe-706f-4685-9594-5d4526b57b85
-- title:
--   Two Variable: norm quadratic Series Coeff le
-- statement:
--   A coarse geometric majorant is sufficient, since the transformation is first proved
--   in an arbitrarily small neighborhood of equal nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSeries.lean#L125-L146
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSeries.lean#L125-L146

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

theorem DirichletTransform.TwoVariable.norm_quadraticSeriesCoeff_le (a c : ℂ) (hc : 1 / 2 ≤ c.re) (m k : ℕ) :
    ‖quadraticSeriesCoeff a c m k‖ ≤ (4 * (‖a‖ + 1)) ^ (2 * m + k) := by sorry
