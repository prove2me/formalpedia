-- Prove2me | Theorems.hex_dd.hex_5b.Thm_HeisenbergDavenport_s1Word_prod_one
-- name    : HeisenbergDavenport.s1Word_prod_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:02:39.744275+00:00
-- url     : https://prove2.me/theorems/dd5b3a05-3bb7-582b-86f9-78eb15cfda83
-- title:
--   S1 Word prod one (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.s1Word_prod_one` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L365-L418

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.s1Word_prod_one (k : Nat) (hk : 1 ≤ k) :
    HEqMod k (hprod k (s1Word k)) hone := by sorry
