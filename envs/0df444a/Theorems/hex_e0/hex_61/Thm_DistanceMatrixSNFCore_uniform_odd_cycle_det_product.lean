-- Prove2me | Theorems.hex_e0.hex_61.Thm_DistanceMatrixSNFCore_uniform_odd_cycle_det_product
-- name    : DistanceMatrixSNFCore.uniform_odd_cycle_det_product
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T10:45:13.752747+00:00
-- url     : https://prove2.me/theorems/e061975e-ce99-572c-899e-ff061f2d39b9
-- title:
--   Uniform odd cycle det product: 17. Uniform odd-cycle cactus / odd-torus SNF product equals determinant
-- statement:
--   17. Uniform odd-cycle cactus / odd-torus SNF product equals determinant.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceMatrixSNFCore.uniform_odd_cycle_det_product` from `src/lean/DistanceMatrixSNFCore.lean` (`ARR-2026-1WKGFYXKXD8WFS93`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Distance Matrices: Cartesian-Wedge Congruence Duality, Arbitrary Block-Cut Invariance, and Cyclic-Gromov Arrowhea", AIRR.SCIENCE record ARR-2026-1WKGFYXKXD8WFS93, https://airr.science/papers/ARR-2026-1WKGFYXKXD8WFS93/ â€” src/lean/DistanceMatrixSNFCore.lean#L160-L173

theorem DistanceMatrixSNFCore.uniform_odd_cycle_det_product (b r : Nat) (hb : b ≥ 2) :
    (2 * r + 1) ^ (b - 2) * (b * (r * (r + 1)) * (2 * r + 1)) =
      b * (r * (r + 1)) * (2 * r + 1) ^ (b - 1) := by sorry
