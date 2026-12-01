-- Prove2me | Theorems.hex_e9.hex_80.Thm_Smith_smith_sigma_de_general
-- name    : Smith.smith_sigma_de_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:08:02.682155+00:00
-- url     : https://prove2.me/theorems/e9808995-5458-5b15-a0b5-fbb7183f6014
-- title:
--   Smith: smith sigma de general
-- statement:
--   Corolario, instancia NUEVA: f = σ (suma de divisores), g = id ⟹
--       det(σ(gcd(i,j)))_{i,j=1}^N = N!. Verificado en Python (eliminación exacta
--       con Fraction) antes de formalizar: N=1..7 da 1,2,6,24,120,720,5040.
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L248-L254
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/SmithDeterminant.lean#L248-L254

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Definitions.hex_04.hex_ba.Def_RiemannRedheffer
import Definitions.hex_e6.hex_5b.Def_SmithDeterminant
set_option autoImplicit true
open Matrix Redheffer
open Smith

theorem Smith.smith_sigma_de_general (N : ℕ) :
    (smithF N (fun n => (∑ d ∈ Nat.divisors n, d : ℤ))).det
      = ∏ i : Fin N, ((i : ℕ) + 1 : ℤ) := by sorry
