-- Prove2me | Theorems.hex_ea.hex_04.Thm_FrechetJordanPetzMlsi_thm05_n3_cartan_block_determinant
-- name    : FrechetJordanPetzMlsi.thm05_n3_cartan_block_determinant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:35:41.23233+00:00
-- url     : https://prove2.me/theorems/ea049dfe-1a97-5188-a3ac-48c564cc32b2
-- title:
--   Thm05 n3 cartan block determinant: Theorem 5: Exact N=3 symmetric-spectrum Cartan block for spec(tau_0) = (1/3 + s, 1/3, 1/3 - s):
-- statement:
--   Theorem 5: Exact N=3 symmetric-spectrum Cartan block for spec(tau_0) = (1/3 + s, 1/3, 1/3 - s):
--       In the 2D traceless Cartan subspace, H_inf = [[1, sqrt(3)*s/2], [sqrt(3)*s/2, 1]] has
--       trace 2, discriminant 3*s^2, and cleared determinant (4*q^2 - 3*p^2) > 0 for |p/q| <= 1/3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm05_n3_cartan_block_determinant` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L67-L88

theorem FrechetJordanPetzMlsi.thm05_n3_cartan_block_determinant (p q : Int) (hq : q > 0) (hbound : 3 * p <= q) (hneg : -q <= 3 * p) :
    4 * q * q - 3 * p * p > 0 /\
    (4 * q) * (4 * q) - 4 * (4 * q * q - 3 * p * p) = 12 * p * p := by sorry
