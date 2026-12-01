-- Prove2me | Theorems.hex_e3.hex_ce.Thm_BSDTwist_a_p_twist
-- name    : BSDTwist.a_p_twist
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T06:04:31.353008+00:00
-- url     : https://prove2.me/theorems/e3ce3bb6-3033-56df-9a60-03af30f5710d
-- title:
--   BSDTwist: a p twist
-- statement:
--   EL TWIST CUADRÁTICO: a_p(E_n) = χ(n)·a_p(E_1), para todo primo p que no
--       divide a n (buena reducción, salvo p=2 que queda fuera por la
--       característica de `quadraticChar`).
--
--   Source: https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDTwist.lean#L35-L58
-- source:
--   https://github.com/joelcanary/lean-theorems-around-millennium-problems/blob/34bfd8551b59e05e781ee18f40ceb618aa48d9ce/BSDTwist.lean#L35-L58

import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Definitions.hex_86.hex_24.Def_BSDTwist
set_option autoImplicit true
open BSDTwist

theorem BSDTwist.a_p_twist (n : ℤ) (p : ℕ) [Fact p.Prime] (hn : (n : ZMod p) ≠ 0) :
    a_p n p = quadraticChar (ZMod p) (n : ZMod p) * a_p 1 p := by sorry
