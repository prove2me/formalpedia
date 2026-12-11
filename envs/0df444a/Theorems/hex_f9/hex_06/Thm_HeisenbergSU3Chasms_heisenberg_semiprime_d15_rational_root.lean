-- Prove2me | Theorems.hex_f9.hex_06.Thm_HeisenbergSU3Chasms_heisenberg_semiprime_d15_rational_root
-- name    : HeisenbergSU3Chasms.heisenberg_semiprime_d15_rational_root
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:58:38.781217+00:00
-- url     : https://prove2.me/theorems/f90620ee-fbf2-56f5-bccf-2208ef57cba5
-- title:
--   Heisenberg semiprime d15 rational root: Exact rational curvature root `-35/2` at semiprime `d = 3 * 5 = 15` (discriminant `900 = 30^2`)
-- statement:
--   Exact rational curvature root `-35/2` at semiprime `d = 3 * 5 = 15` (discriminant `900 = 30^2`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergSU3Chasms.heisenberg_semiprime_d15_rational_root` from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L277-L286

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.heisenberg_semiprime_d15_rational_root :
    let p : Rat := 3
    let q : Rat := 5
    let disc : Rat := 4*p*p*q*q + 4*p*p*q + 4*p*q*q + p*p + q*q - 46*p*q + 24*p + 24*q - 16
    let lam : Rat := -35 / 2
    disc = 30 * 30 ∧
    (-4 * lam * lam - 4 * lam * p * q + 4 * lam * p + 4 * lam * q + 8 * lam +
     3 * p * p * q * q + 6 * p * p * q + 6 * p * q * q - 44 * p * q + 20 * p + 20 * q - 20) = 0 := by sorry
