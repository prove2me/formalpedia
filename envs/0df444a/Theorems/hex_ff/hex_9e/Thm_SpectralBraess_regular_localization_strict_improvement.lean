-- Prove2me | Theorems.hex_ff.hex_9e.Thm_SpectralBraess_regular_localization_strict_improvement
-- name    : SpectralBraess.regular_localization_strict_improvement
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:03:38.776593+00:00
-- url     : https://prove2.me/theorems/ff9e612c-c7e9-5989-a23c-ab15c8bf553f
-- title:
--   Regular localization strict improvement: Theorem 4(a): Strict improvement of the r-regular localization bound Phi_reg(r, lam) > r/(r+1)!
-- statement:
--   Theorem 4(a): Strict improvement of the r-regular localization bound Phi_reg(r, lam) > r/(r+1)!
--       For any r >= 1 and any positive t > 0 (represented as rational p/q > 0, so W* = r^2*p^2/(2*q^2) > 0):
--       (2*r + W*) / (2*r + 2 + W*) > r / (r + 1).
--       Cleared of denominators: (2*r + W)*(r + 1) > r*(2*r + 2 + W)  <=>  W > 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralBraess.regular_localization_strict_improvement` from `src/lean/SpectralBraessCore.lean` (`ARR-2026-72HMHCW14F9FKRZD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantitative Laws for the Spectral Braess Paradox: Multiplicative Weyl Bounds, Degeneracy Immunity, and the Asymmetric Cheeger-Spectral Rift", AIRR.SCIENCE record ARR-2026-72HMHCW14F9FKRZD, https://airr.science/papers/ARR-2026-72HMHCW14F9FKRZD/ (DOI: 10.5281/zenodo.24641970) — src/lean/SpectralBraessCore.lean#L251-L260

theorem SpectralBraess.regular_localization_strict_improvement (r W : Int) (hW : 0 < W) :
    r * (2 * r + 2 + W) < (2 * r + W) * (r + 1) := by sorry
