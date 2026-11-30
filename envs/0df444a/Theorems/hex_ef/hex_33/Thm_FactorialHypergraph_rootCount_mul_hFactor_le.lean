-- Prove2me | Theorems.hex_ef.hex_33.Thm_FactorialHypergraph_rootCount_mul_hFactor_le
-- name    : FactorialHypergraph.rootCount_mul_hFactor_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:36:53.994755+00:00
-- url     : https://prove2.me/theorems/ef3346aa-31a4-4882-b27f-5f2fcd06d773
-- title:
--   Factorial Hypergraph: root Count mul h Factor le
-- statement:
--   **The majorant property.**  `R(m) · h(m) ≤ gMaj(m)` for every `m ≥ 1`.
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L249-L308
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Roots.lean#L249-L308

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.rootCount_mul_hFactor_le {m : ℕ} (hm : m ≠ 0) :
    (rootCount m : ℝ) * hFactor m ≤ gMaj m := by sorry
