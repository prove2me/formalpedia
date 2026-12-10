-- Prove2me | Theorems.hex_f8.hex_9d.Thm_SpectralBraess_psi_constant_term_factorization
-- name    : SpectralBraess.psi_constant_term_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:03:20.903399+00:00
-- url     : https://prove2.me/theorems/f89ddfe3-f9d8-5a4a-82ab-7e1ad73ceab5
-- title:
--   Psi constant term factorization: Theorem 3(c): Exact discriminant positivity and reconciliation at lam -> 0+ for Psi(r, s; lam)
-- statement:
--   Theorem 3(c): Exact discriminant positivity and reconciliation at lam -> 0+ for Psi(r, s; lam).
--       Clearing (r+1)*(s+1) from the trace/det of the 2x2 matrix gives the quadratic in theta:
--       (r+1)*(s+1)*theta^2 - [(lam*r + 1)*(s+1) + (lam*s + 1)*(r+1)]*theta + [(lam*r + 1)*(lam*s + 1) - 1] = 0.
--       Its constant term factors cleanly as lam * (lam*r*s + r + s), while the linear term at lam = 0
--       is -(r + s + 2), yielding lim_{lam -> 0+} Psi(r, s; lam) / lam = (r + s) / (r + s + 2)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SpectralBraess.psi_constant_term_factorization` from `src/lean/SpectralBraessCore.lean` (`ARR-2026-72HMHCW14F9FKRZD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantitative Laws for the Spectral Braess Paradox: Multiplicative Weyl Bounds, Degeneracy Immunity, and the Asymmetric Cheeger-Spectral Rift", AIRR.SCIENCE record ARR-2026-72HMHCW14F9FKRZD, https://airr.science/papers/ARR-2026-72HMHCW14F9FKRZD/ (DOI: 10.5281/zenodo.24641970) — src/lean/SpectralBraessCore.lean#L161-L170

theorem SpectralBraess.psi_constant_term_factorization (r s lam : Int) :
    (lam * r + 1) * (lam * s + 1) - 1 = lam * (lam * (r * s) + r + s) := by sorry
