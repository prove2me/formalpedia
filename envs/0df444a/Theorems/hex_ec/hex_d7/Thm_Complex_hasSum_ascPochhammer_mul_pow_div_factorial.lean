-- Prove2me | Theorems.hex_ec.hex_d7.Thm_Complex_hasSum_ascPochhammer_mul_pow_div_factorial
-- name    : Complex.hasSum_ascPochhammer_mul_pow_div_factorial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:58:46.312948+00:00
-- url     : https://prove2.me/theorems/ecd77dac-73a7-478e-9d02-46c92bfab51b
-- title:
--   Complex: has Sum asc Pochhammer mul pow div factorial
-- statement:
--   The binomial series \(\sum (a)_n t^n / n! = (1-t)^{-a}\) inside the unit disk.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BinomialSeries.lean#L38-L53
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/BinomialSeries.lean#L38-L53

module
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
set_option autoImplicit true
@[expose] public section
open scoped Topology
public section
noncomputable section
open Complex

theorem Complex.hasSum_ascPochhammer_mul_pow_div_factorial (a t : ℂ) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦
      (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * t ^ n)
      (1 / (1 - t) ^ a) := by sorry
