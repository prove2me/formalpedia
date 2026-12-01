-- Prove2me | Theorems.hex_f7.hex_eb.Thm_SmithLCMForma_sum_moebius_mul_id
-- name    : SmithLCMForma.sum_moebius_mul_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:09:14.021638+00:00
-- url     : https://prove2.me/theorems/f7eb3df9-720b-57b0-bf50-90e5a0a0cd0a
-- title:
--   Smith LCMForma: sum moebius mul id
-- statement:
--   La instancia que necesita el determinante del lcm: `f = id` sobre ℚ, es
--       decir `Σ_{d|n} μ(d)·d = Π_{p|n} (1-p)`.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCMForma.lean#L72-L79
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithLCMForma.lean#L72-L79

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic
import Definitions.hex_e5.hex_a3.Def_SmithLCMForma
set_option autoImplicit true
open ArithmeticFunction Finset UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius
open SmithLCMForma
variable {R : Type*} [CommRing R]

theorem SmithLCMForma.sum_moebius_mul_id {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (μ d : ℚ) * (d : ℚ)
      = ∏ p ∈ n.primeFactors, (1 - (p : ℚ)) := by sorry
