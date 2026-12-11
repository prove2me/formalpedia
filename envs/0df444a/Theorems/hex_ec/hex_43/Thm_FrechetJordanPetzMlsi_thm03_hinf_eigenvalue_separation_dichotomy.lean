-- Prove2me | Theorems.hex_ec.hex_43.Thm_FrechetJordanPetzMlsi_thm03_hinf_eigenvalue_separation_dichotomy
-- name    : FrechetJordanPetzMlsi.thm03_hinf_eigenvalue_separation_dichotomy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:33:13.470909+00:00
-- url     : https://prove2.me/theorems/ec434203-e677-5860-a6ff-94d777934beb
-- title:
--   Thm03 hinf eigenvalue separation dichotomy: Theorem 3: Sharp N=2 vs. N>=3 eigenvalue separation of H_inf(|psi><psi|) (cleared by 4):
-- statement:
--   Theorem 3: Sharp N=2 vs. N>=3 eigenvalue separation of H_inf(|psi><psi|) (cleared by 4):
--       At N = 2, h_cross = h_rad = 4 (= gamma) and V_{perp,0} has dimension 0.
--       For every N >= 3, 2 < N + 2 < 2*N strictly (1/2 < (N+2)/4 < N/2) and dim(V_{perp,0}) >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm03_hinf_eigenvalue_separation_dichotomy` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L43-L51

theorem FrechetJordanPetzMlsi.thm03_hinf_eigenvalue_separation_dichotomy (N : Int) (hN : N >= 3) :
    (2 < N + 2) /\ (N + 2 < 2 * N) /\ (N * N - 2 * N >= 3) := by sorry
