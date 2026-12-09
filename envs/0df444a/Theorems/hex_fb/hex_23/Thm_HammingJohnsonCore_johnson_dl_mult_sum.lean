-- Prove2me | Theorems.hex_fb.hex_23.Thm_HammingJohnsonCore_johnson_dl_mult_sum
-- name    : HammingJohnsonCore.johnson_dl_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:26:24.708613+00:00
-- url     : https://prove2.me/theorems/fb23e768-cc8a-5f34-b140-5508d456800c
-- title:
--   Johnson dl mult sum (ARR-2026-5S3E53Z9KX9ZRSVR)
-- statement:
--   Formalized theorem `HammingJohnsonCore.johnson_dl_mult_sum` from **Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms of q-ary Hamming Graphs H(d,q) and Johnson Graphs J(n,k)** (`ARR-2026-5S3E53Z9KX9ZRSVR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L163-L165

theorem HammingJohnsonCore.johnson_dl_mult_sum (N n : Nat) (hn : 2 ≤ n) (hN : 2 * n ≤ N) :
    (n - 2) + 1 + 1 + (N - 2 * n) + 1 + (n - 2) + 1 = N := by sorry
