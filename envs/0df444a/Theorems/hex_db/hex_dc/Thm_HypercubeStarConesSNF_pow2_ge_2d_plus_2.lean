-- Prove2me | Theorems.hex_db.hex_dc.Thm_HypercubeStarConesSNF_pow2_ge_2d_plus_2
-- name    : HypercubeStarConesSNF.pow2_ge_2d_plus_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:15:16.595024+00:00
-- url     : https://prove2.me/theorems/dbdcd7c4-f818-5a86-bb97-ce09e863fd08
-- title:
--   Pow2 ge 2d plus 2 (ARR-2026-3RS4PXJZTF9AF9D2)
-- statement:
--   Formalized theorem `HypercubeStarConesSNF.pow2_ge_2d_plus_2` from **Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-Star Cones** (`ARR-2026-3RS4PXJZTF9AF9D2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L37-L48

theorem HypercubeStarConesSNF.pow2_ge_2d_plus_2 (d : Nat) (hd : 3 ≤ d) : 2 * d + 2 ≤ 2 ^ d := by sorry
