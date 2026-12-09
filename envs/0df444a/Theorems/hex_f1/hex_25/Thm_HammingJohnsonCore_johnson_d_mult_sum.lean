-- Prove2me | Theorems.hex_f1.hex_25.Thm_HammingJohnsonCore_johnson_d_mult_sum
-- name    : HammingJohnsonCore.johnson_d_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:26:18.498177+00:00
-- url     : https://prove2.me/theorems/f12506be-2bf0-5322-8952-9ae46d202595
-- title:
--   Johnson d mult sum: 8. Johnson graph J(n, k) D and D^L multiplicity conservation (N >= 2n, n >= 2)
-- statement:
--   8. Johnson graph J(n, k) D and D^L multiplicity conservation (N >= 2n, n >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HammingJohnsonCore.johnson_d_mult_sum` from `src/lean/HammingJohnsonDistanceSNFCore.lean` (`ARR-2026-5S3E53Z9KX9ZRSVR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Low-Rank Primitive Metric Decoupling for Association Schemes: Exact Distance, Distance Laplacian, and Distance Signless Laplacian Smith Normal Forms o", AIRR.SCIENCE record ARR-2026-5S3E53Z9KX9ZRSVR, https://airr.science/papers/ARR-2026-5S3E53Z9KX9ZRSVR/ â€” src/lean/HammingJohnsonDistanceSNFCore.lean#L158-L161

theorem HammingJohnsonCore.johnson_d_mult_sum (N n : Nat) (hn : 2 ≤ n) (hN : n ≤ N) :
    (n - 2) + 1 + 1 + (N - n) = N := by sorry
