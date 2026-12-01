-- Prove2me | Theorems.hex_e0.hex_18.Thm_Redheffer_suma_a_mertens
-- name    : Redheffer.suma_a_mertens
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:03:46.617719+00:00
-- url     : https://prove2.me/theorems/e0189813-f156-51ce-866d-7ff6202228f7
-- title:
--   Redheffer: suma a mertens
-- statement:
--   Con u=[0,1,…,1], el crux da exactamente M(n)−1: Σ_{k=2}^{n} μ(k).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L235-L250
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/RiemannRedheffer.lean#L235-L250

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

theorem Redheffer.suma_a_mertens (N : ℕ) :
    (∑ j : Fin (N + 1), (if j = 0 then (0 : ℤ) else murow N j)) = mertens (N + 1) - 1 := by sorry
