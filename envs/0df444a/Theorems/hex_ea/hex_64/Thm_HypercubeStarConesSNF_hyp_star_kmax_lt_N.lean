-- Prove2me | Theorems.hex_ea.hex_64.Thm_HypercubeStarConesSNF_hyp_star_kmax_lt_N
-- name    : HypercubeStarConesSNF.hyp_star_kmax_lt_N
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:16:48.430778+00:00
-- url     : https://prove2.me/theorems/ea64060f-dee2-5989-8b30-295c81cba50d
-- title:
--   Hyp star kmax lt N: Global diameter-2 upper bound: d + m + dm < 2^d (m + 1) - 1 for all d >= 2, m >= 2
-- statement:
--   Global diameter-2 upper bound: d + m + dm < 2^d (m + 1) - 1 for all d >= 2, m >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HypercubeStarConesSNF.hyp_star_kmax_lt_N` from `src/lean/HypercubeStarConesSNFCore.lean` (`ARR-2026-3RS4PXJZTF9AF9D2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact 3x3 Star-Walsh Quotients, Quadratic-Line Distance Collapses, Pell-Lucas Cartesian Square Trees, and Cross-Channel Parity Inversion on Multi-Hub Hypercube-", AIRR.SCIENCE record ARR-2026-3RS4PXJZTF9AF9D2, https://airr.science/papers/ARR-2026-3RS4PXJZTF9AF9D2/ — src/lean/HypercubeStarConesSNFCore.lean#L60-L71

theorem HypercubeStarConesSNF.hyp_star_kmax_lt_N (d m : Nat) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    d + m + d * m < 2 ^ d * (m + 1) - 1 := by sorry
