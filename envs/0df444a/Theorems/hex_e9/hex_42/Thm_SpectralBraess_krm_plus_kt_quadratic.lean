-- Prove2me | Theorems.hex_e9.hex_42.Thm_SpectralBraess_krm_plus_kt_quadratic
-- name    : SpectralBraess.krm_plus_kt_quadratic
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:03:26.670936+00:00
-- url     : https://prove2.me/theorems/e942ee87-2ac3-52ed-bb68-f2e19814ed0b
-- title:
--   Krm plus kt quadratic: Theorem 1(b) & Theorem 4(b): Exact characteristic quadratic derivation for K_{r, m} + K_t
-- statement:
--   Theorem 1(b) & Theorem 4(b): Exact characteristic quadratic derivation for K_{r, m} + K_t.
--       Expanding t*q*(1 - L) + m*(r - q*L)*(1 - L) + (m - t)*(r - q*L) with q = r + t - 1
--       gives m*q*L^2 - m*(r + 2*q)*L + (2*m*r + t*(t - 1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralBraess.krm_plus_kt_quadratic` from `src/lean/SpectralBraessCore.lean` (`ARR-2026-72HMHCW14F9FKRZD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantitative Laws for the Spectral Braess Paradox: Multiplicative Weyl Bounds, Degeneracy Immunity, and the Asymmetric Cheeger-Spectral Rift", AIRR.SCIENCE record ARR-2026-72HMHCW14F9FKRZD, https://airr.science/papers/ARR-2026-72HMHCW14F9FKRZD/ (DOI: 10.5281/zenodo.24641970) — src/lean/SpectralBraessCore.lean#L176-L196

theorem SpectralBraess.krm_plus_kt_quadratic (r t m L : Int) :
    let q := r + t - 1
    t * q * (1 - L) + m * (r - q * L) * (1 - L) + (m - t) * (r - q * L) =
    m * q * (L * L) - m * (r + 2 * q) * L + (2 * m * r + t * (t - 1)) := by sorry
