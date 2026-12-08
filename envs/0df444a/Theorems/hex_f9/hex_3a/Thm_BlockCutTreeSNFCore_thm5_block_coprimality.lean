-- Prove2me | Theorems.hex_f9.hex_3a.Thm_BlockCutTreeSNFCore_thm5_block_coprimality
-- name    : BlockCutTreeSNFCore.thm5_block_coprimality
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:46:54.482573+00:00
-- url     : https://prove2.me/theorems/f93a8af1-337d-55ba-ab30-70d38698bbcd
-- title:
--   Thm5 block coprimality: Theorem 5: Odd-Cycle and Complete-Graph Coprimality for Block-Cut Arrowhead SNF
-- statement:
--   Theorem 5: Odd-Cycle and Complete-Graph Coprimality for Block-Cut Arrowhead SNF.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BlockCutTreeSNFCore.thm5_block_coprimality` from `src/lean/BlockCutTreeSNFCore.lean` (`ARR-2026-1HWSA8F7RQ8J3RSR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Block-Cut Tree Unimodular Congruence, Integral Graham-Hoffman-Hosoya Invariance, Closed-Form Smith Normal Forms of All Block and Cactus Graphs, and Sa", AIRR.SCIENCE record ARR-2026-1HWSA8F7RQ8J3RSR, https://airr.science/papers/ARR-2026-1HWSA8F7RQ8J3RSR/ â€” src/lean/BlockCutTreeSNFCore.lean#L86-L108

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem BlockCutTreeSNFCore.thm5_block_coprimality (h c : Nat) :
    Nat.gcd (2 * h + 1) (h * (h + 1)) = 1 ∧ Nat.gcd (c + 1) c = 1 := by sorry
