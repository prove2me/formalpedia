-- Prove2me | Theorems.hex_eb.hex_04.Thm_HeisenbergSU3Chasms_sumN_const
-- name    : HeisenbergSU3Chasms.sumN_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:57:44.052082+00:00
-- url     : https://prove2.me/theorems/eb0421fd-078a-5d87-93c2-257b82444a8a
-- title:
--   Sum N const (ARR-2026-6SJDZXK0NV96MVZ6)
-- statement:
--   Formalized theorem `HeisenbergSU3Chasms.sumN_const` from **Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matrix-Pencil Stabilization of Complete Bakry-Emery Curvature, and Entanglement-Witness Chasms Across the Miller-Blichfeldt-Dickson SU(3) Subgroups** (`ARR-2026-6SJDZXK0NV96MVZ6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HeisenbergSU3Chasms.lean` (`ARR-2026-6SJDZXK0NV96MVZ6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Bidirectional Divergent (-infinity vs. +infinity) Representation Curvature Chasms on Finite Heisenberg Groups, Exact Divisor-Class and Pillai GCD-Sum Laws, Matr", AIRR.SCIENCE record ARR-2026-6SJDZXK0NV96MVZ6, https://airr.science/papers/ARR-2026-6SJDZXK0NV96MVZ6/ (DOI: 10.5281/zenodo.24827674) — lean/HeisenbergSU3Chasms.lean#L87-L94

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem HeisenbergSU3Chasms.sumN_const (n : Nat) (c : Rat) :
    sumN n (fun _ => c) = (n : Rat) * c := by sorry
