-- Prove2me | Theorems.hex_e4.hex_ac.Thm_UniversalHermitianLaplacianEnergy_convex_comb_basin1_identity
-- name    : UniversalHermitianLaplacianEnergy.convex_comb_basin1_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:48:15.873187+00:00
-- url     : https://prove2.me/theorems/e4ac9dfd-4dca-5c2e-8e08-f31125776399
-- title:
--   Convex comb basin1 identity: Exact density-canceling convex combination for Basin I (`0 <= k <= n/2`,
-- statement:
--   Exact density-canceling convex combination for Basin I (`0 <= k <= n/2`,
--       Theorem 1.1): taking `(n - 2 k)` times Bound (1) plus `(2 k)` times Bound (2)
--       eliminates the edge-weight sum `m` identically over `Int`:
--         `(n - 2 k) * (2 k n^2 - 4 m k n) + (2 k) * (2 m n^2 - 4 m k n + k^2 n)
--          = 2 * k * (n - k)^2 * n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `UniversalHermitianLaplacianEnergy.convex_comb_basin1_identity` from `src/lean/UniversalHermitianLaplacianEnergyCore.lean` (`ARR-2026-0YM7E8W5AE8DJ952`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Weighted Hermitian Laplacian Energy Law 8/27 n^2, Dual-Basin Stability, and Three-Tier Finite-Order Separation", AIRR.SCIENCE record ARR-2026-0YM7E8W5AE8DJ952, https://airr.science/papers/ARR-2026-0YM7E8W5AE8DJ952/ (DOI: 10.5281/zenodo.24731566) â€” src/lean/UniversalHermitianLaplacianEnergyCore.lean#L46-L123

theorem UniversalHermitianLaplacianEnergy.convex_comb_basin1_identity (n k m : Int) :
    (n - 2 * k) * (2 * k * (n * n) - 4 * m * k * n)
      + (2 * k) * (2 * m * (n * n) - 4 * m * k * n + k * k * n)
      = 2 * k * ((n - k) * (n - k)) * n := by sorry
