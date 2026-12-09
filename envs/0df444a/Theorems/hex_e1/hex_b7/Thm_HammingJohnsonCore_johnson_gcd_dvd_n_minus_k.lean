-- Prove2me | Theorems.hex_e1.hex_b7.Thm_HammingJohnsonCore_johnson_gcd_dvd_n_minus_k
-- name    : HammingJohnsonCore.johnson_gcd_dvd_n_minus_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:26:12.516991+00:00
-- url     : https://prove2.me/theorems/e1b73c01-42de-5f3d-adca-02cdc1557949
-- title:
--   Johnson gcd dvd n minus k (ARR-2026-5S3E53Z9KX9ZRSVR)
-- statement:
--   Formalized theorem `HammingJohnsonCore.johnson_gcd_dvd_n_minus_k` from **Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms of q-ary Hamming Graphs H(d,q) and Johnson Graphs J(n,k)** (`ARR-2026-5S3E53Z9KX9ZRSVR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L137-L141

theorem HammingJohnsonCore.johnson_gcd_dvd_n_minus_k (n k : Nat) (hk : k ≤ n) :
    Nat.gcd n k ∣ (n - k) := by sorry
