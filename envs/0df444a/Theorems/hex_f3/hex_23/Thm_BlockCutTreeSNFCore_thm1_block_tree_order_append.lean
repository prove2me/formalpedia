-- Prove2me | Theorems.hex_f3.hex_23.Thm_BlockCutTreeSNFCore_thm1_block_tree_order_append
-- name    : BlockCutTreeSNFCore.thm1_block_tree_order_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:46:10.518617+00:00
-- url     : https://prove2.me/theorems/f3238ed1-c496-57bd-92f6-2f3b15f3eb16
-- title:
--   Thm1 block tree order append (ARR-2026-1HWSA8F7RQ8J3RSR)
-- statement:
--   Formalized theorem `BlockCutTreeSNFCore.thm1_block_tree_order_append` from **Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya Invariance, Closed-Form Smith Normal Forms of All Block and Cactus Graphs, and Saturated-Kernel Pseudodeterminant Splitting** (`ARR-2026-1HWSA8F7RQ8J3RSR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BlockCutTreeSNFCore.lean` (`ARR-2026-1HWSA8F7RQ8J3RSR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya Invariance, Closed-Form Smith Normal Forms of All Block and Cactus Graphs, and Sa", AIRR.SCIENCE record ARR-2026-1HWSA8F7RQ8J3RSR, https://airr.science/papers/ARR-2026-1HWSA8F7RQ8J3RSR/ â€” src/lean/BlockCutTreeSNFCore.lean#L22-L30

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem BlockCutTreeSNFCore.thm1_block_tree_order_append (bs1 bs2 : List Nat) :
    blockTreeOrder (bs1 ++ bs2) + 1 = blockTreeOrder bs1 + blockTreeOrder bs2 := by sorry
