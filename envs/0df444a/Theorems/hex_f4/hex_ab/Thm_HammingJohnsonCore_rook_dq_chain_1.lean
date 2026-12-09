-- Prove2me | Theorems.hex_f4.hex_ab.Thm_HammingJohnsonCore_rook_dq_chain_1
-- name    : HammingJohnsonCore.rook_dq_chain_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:26:53.175594+00:00
-- url     : https://prove2.me/theorems/f4ab35ce-db23-5920-8020-b4d60613e977
-- title:
--   Rook dq chain 1: 11. Rook D^Q(H(2, q)) divisibility chain: t | (2q-3)*t | q*(2q-3)*t | 2*q^2*(2q-3)*t
-- statement:
--   11. Rook D^Q(H(2, q)) divisibility chain: t | (2q-3)*t | q*(2q-3)*t | 2*q^2*(2q-3)*t.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HammingJohnsonCore.rook_dq_chain_1` from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L185-L188

theorem HammingJohnsonCore.rook_dq_chain_1 (q t : Nat) :
    t ∣ ((2 * q - 3) * t) := by sorry
