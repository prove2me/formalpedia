-- Prove2me | Theorems.hex_e2.hex_56.Thm_Redheffer_suma_mu_divisores
-- name    : Redheffer.suma_mu_divisores
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:39.212785+00:00
-- url     : https://prove2.me/theorems/e256c138-fba7-5d8c-a90d-5514f1634a09
-- title:
--   Redheffer: suma mu divisores
-- statement:
--   La identidad de Möbius, en forma de suma sobre divisores: Σ_{d∣k} μ(d) =
--       [k=1]. Es `ArithmeticFunction.moebius_mul_coe_zeta` traducida.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L140-L145
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L140-L145

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
set_option autoImplicit true
open Matrix
open scoped ArithmeticFunction.Moebius
open Redheffer

theorem Redheffer.suma_mu_divisores (k : ℕ) :
    (∑ d ∈ Nat.divisors k, (μ d : ℤ)) = if k = 1 then 1 else 0 := by sorry
