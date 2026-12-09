-- Prove2me | Theorems.hex_e9.hex_51.Thm_GromovDistanceSNFCore_gromov_offblock_cancel
-- name    : GromovDistanceSNFCore.gromov_offblock_cancel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:03:06.391873+00:00
-- url     : https://prove2.me/theorems/e9512bc9-d1ab-56b2-8237-ca5593692cee
-- title:
--   Gromov offblock cancel: 1. Core Gromov-product off-block cancellation identity:
-- statement:
--   1. Core Gromov-product off-block cancellation identity:
--       (d(x,p(y)) + d(p(y),y)) - (d(p(x),p(y)) + d(p(y),y)) - d(x,p(y)) + d(p(x),p(y)) = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GromovDistanceSNFCore.gromov_offblock_cancel` from `src/lean/GromovDistanceSNFCore.lean` (`ARR-2026-5YV4MYKDFN89BT4P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Gromov-Product Congruence for Graph Distance Matrices: Topology Invariance of Weighted Block-Cut Graphs, Pairwise-Coprime Weighted Trees, Mix", AIRR.SCIENCE record ARR-2026-5YV4MYKDFN89BT4P, https://airr.science/papers/ARR-2026-5YV4MYKDFN89BT4P/ â€” src/lean/GromovDistanceSNFCore.lean#L17-L21

theorem GromovDistanceSNFCore.gromov_offblock_cancel (a b c : Int) :
    (a + c) - (b + c) - a + b = 0 := by sorry
