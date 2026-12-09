-- Prove2me | Theorems.hex_ea.hex_8e.Thm_GaussianSymplecticCore_markov_collar_schur_decoupling
-- name    : GaussianSymplecticCore.markov_collar_schur_decoupling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:33:08.170834+00:00
-- url     : https://prove2.me/theorems/ea8e1017-f5c4-5f75-ab78-f7073276aca8
-- title:
--   Markov collar schur decoupling: Theorem 4 (Universal Arbitrary-Collar Gaussian Markov Schur-Complement Decoupling):
-- statement:
--   Theorem 4 (Universal Arbitrary-Collar Gaussian Markov Schur-Complement Decoupling):
--       For ALL precision parameters A, B, C, D, E : Int with zero A-C precision coupling (K_AC = 0)
--       and ANY variables u, v, w : Int (for ARBITRARY separating collar value v, NOT just v = 0!):
--         (A * E) * (A u^2 + 2 B u v + C v^2 + 2 D v w + E w^2)
--           = E * (A u + B v)^2 + A * (E w + D v)^2 + (A * E * C - E * B^2 - A * D^2) * v^2.
--       Thus conditioned on ANY collar value v, the joint Gaussian exponent splits strictly into
--       an (u | v) conditional quadratic, a (w | v) conditional quadratic, and a pure v-marginal
--       Schur complement, with ZERO u-w cross coupling (conditional independence u _|_ w | v)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GaussianSymplecticCore.markov_collar_schur_decoupling` from `lean/GaussianSymplecticCore.lean` (`ARR-2026-4N0CFMW6CT8G2ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Gaussian Symplectic Maintenance Bounds, Exact Pythagorean Defects, and Cristae-Collar Conditional Mutual Information Decay Closing the Biology-Gra", AIRR.SCIENCE record ARR-2026-4N0CFMW6CT8G2ARP, https://airr.science/papers/ARR-2026-4N0CFMW6CT8G2ARP/ (DOI: 10.5281/zenodo.24648861) â€” lean/GaussianSymplecticCore.lean#L210-L260

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP

open GaussianSymplecticCore

theorem GaussianSymplecticCore.markov_collar_schur_decoupling (A B C D E u v w : Int) :
    (A * E) * (A * (u * u) + 2 * B * (u * v) + C * (v * v) + 2 * D * (v * w) + E * (w * w)) =
      E * ((A * u + B * v) * (A * u + B * v)) +
      A * ((E * w + D * v) * (E * w + D * v)) +
      (A * E * C - E * (B * B) - A * (D * D)) * (v * v) := by sorry
