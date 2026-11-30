-- Prove2me | Theorems.hex_dd.hex_91.Thm_syracuse_descent_fifteen_mod16_mod1048576_step17_mod134217728_chunk3
-- name    : syracuse_descent_fifteen_mod16_mod1048576_step17_mod134217728_chunk3
-- status  : Proved
-- author  : @Siyuan Chen
-- created : 2026-11-23T18:35:52.136854+00:00
-- url     : https://prove2.me/theorems/dd91ade4-f9f3-46b5-9c38-3cf7be5442fb
-- title:
--   Uniform 17-step Syracuse descent, chunk 3 of 10 modulo $2^{27}$
-- statement:
--   For every natural number $n$ whose residue modulo $2^{27}$ lies in the list `syrFifteenStep17Chunk3`, the Syracuse map descends in 17 accelerated steps: $$T^{17}(n) < n .$$ The class certificate replays 16 exact rows and a truncated terminal row inside the budget $27$.
-- source:
--   https://en.wikipedia.org/wiki/Collatz_conjecture; the accelerated (Syracuse) map T(n) = (3n+1)/2^v2(3n+1) of the Collatz descent programme on the Collatz Conjecture mission; row certificate architecture of CollatzFrontier.syracuse_terminal_budget_of_descent

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Definitions.hex_5d.hex_60.Def_syrFifteenStep17Chunk3
set_option maxRecDepth 16384

theorem syracuse_descent_fifteen_mod16_mod1048576_step17_mod134217728_chunk3 (n : ℕ)
    (h : n % 134217728 ∈ syrFifteenStep17Chunk3) :
    syracuseStep^[17] n < n := by sorry
