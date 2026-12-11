-- Prove2me | Theorems.hex_f4.hex_fe.Thm_FrechetJordanPetzMlsi_thm18_sld_anisotropy_exact_identity
-- name    : FrechetJordanPetzMlsi.thm18_sld_anisotropy_exact_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:34:30.518423+00:00
-- url     : https://prove2.me/theorems/f4fea08f-f396-5fe7-a844-998f60015b86
-- title:
--   Thm18 sld anisotropy exact identity: Theorem 18: Exact SLD Bloch anisotropy identity at T = 0, T_1 = T_2:
-- statement:
--   Theorem 18: Exact SLD Bloch anisotropy identity at T = 0, T_1 = T_2:
--       With r^2 = g^2 / (g^2 + 4*Om^2), 1 - r^2 = 4*Om^2 / (g^2 + 4*Om^2), so
--       rho_{m,SLD}^2 = 1 / (1 - r^2) = (g^2 + 4*Om^2) / (4*Om^2) and rho^2 - 1 = g^2 / (4*Om^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrechetJordanPetzMlsi.thm18_sld_anisotropy_exact_identity` from `lean/FrechetJordanPetzMlsi.lean` (`ARR-2026-2D3BHGCZF59WRBFZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Frechet-Jordan Equivariance, the Sharp N=2 vs. N>=3 Entropic Curvature Dichotomy, Petz Monotone-Metric Classification, and Exact N-Dimensional Global ", AIRR.SCIENCE record ARR-2026-2D3BHGCZF59WRBFZ, https://airr.science/papers/ARR-2026-2D3BHGCZF59WRBFZ/ — lean/FrechetJordanPetzMlsi.lean#L201-L208

theorem FrechetJordanPetzMlsi.thm18_sld_anisotropy_exact_identity (g Om : Int) :
    (g * g + 4 * Om * Om) - g * g = 4 * Om * Om /\
    (g * g + 4 * Om * Om) * (g * g + 4 * Om * Om) - (4 * Om * Om) * (4 * Om * Om)
    = g * g * (g * g + 8 * Om * Om) := by sorry
