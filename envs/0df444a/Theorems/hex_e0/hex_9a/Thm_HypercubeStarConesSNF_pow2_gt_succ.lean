-- Prove2me | Theorems.hex_e0.hex_9a.Thm_HypercubeStarConesSNF_pow2_gt_succ
-- name    : HypercubeStarConesSNF.pow2_gt_succ
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:15:11.264507+00:00
-- url     : https://prove2.me/theorems/e09a9e8c-61a0-595e-a3fd-70e4a3123ffd
-- title:
--   Pow2 gt succ (ARR-2026-3RS4PXJZTF9AF9D2)
-- statement:
--   Formalized theorem `HypercubeStarConesSNF.pow2_gt_succ` from **Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-Star Cones** (`ARR-2026-3RS4PXJZTF9AF9D2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L24-L35

theorem HypercubeStarConesSNF.pow2_gt_succ (d : Nat) (hd : 2 ≤ d) : d + 1 < 2 ^ d := by sorry
