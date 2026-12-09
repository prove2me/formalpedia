-- Prove2me | Theorems.hex_ef.hex_9c.Thm_HammingJohnsonCore_low_rank_decoupling_dim
-- name    : HammingJohnsonCore.low_rank_decoupling_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:25:08.14327+00:00
-- url     : https://prove2.me/theorems/ef9c64dc-8522-532e-bb51-92ba12bef497
-- title:
--   Low rank decoupling dim: 1. Universal low-rank decoupling multiplicity balance: r + (N - 2r) + r = N
-- statement:
--   1. Universal low-rank decoupling multiplicity balance: r + (N - 2r) + r = N.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HammingJohnsonCore.low_rank_decoupling_dim` from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L15-L18

theorem HammingJohnsonCore.low_rank_decoupling_dim (N r : Nat) (h : 2 * r ≤ N) :
    r + (N - 2 * r) + r = N := by sorry
