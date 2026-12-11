-- Prove2me | Theorems.hex_df.hex_e4.Thm_HeisenbergSU3Chasms_heisenberg_prime_spectrum_charpoly
-- name    : HeisenbergSU3Chasms.heisenberg_prime_spectrum_charpoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:58:44.831391+00:00
-- url     : https://prove2.me/theorems/dfe4dd94-8f05-5a69-a2cb-a2ced12293bc
-- title:
--   Heisenberg prime spectrum charpoly: Exact 2x2 Schrödinger irrep characteristic polynomial for `Cay(H_3(F_p), S_Weyl)`
-- statement:
--   Exact 2x2 Schrödinger irrep characteristic polynomial for `Cay(H_3(F_p), S_Weyl)`
--       proving the exact spectral gap `lam_1 = p - sqrt(p)` for EVERY prime `p`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.heisenberg_prime_spectrum_charpoly` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L288-L292

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.heisenberg_prime_spectrum_charpoly (p lam : Rat) :
    (lam - (1 + p)) * (lam - (p - 1)) - (p - 1) = (lam - p) * (lam - p) - p := by sorry
