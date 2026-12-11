-- Prove2me | Theorems.hex_eb.hex_b4.Thm_HeisenbergDavenport_nat_mod_zero_ge
-- name    : HeisenbergDavenport.nat_mod_zero_ge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:01:51.284829+00:00
-- url     : https://prove2.me/theorems/ebb417f9-bffb-55bf-ae06-ac502936bf51
-- title:
--   Nat mod zero ge: Helper for `Nat`: if `1 ≤ a` and `a % p = 0`, then `p ≤ a`
-- statement:
--   Helper for `Nat`: if `1 ≤ a` and `a % p = 0`, then `p ≤ a`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergDavenport.nat_mod_zero_ge` from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L492-L498

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.nat_mod_zero_ge (a p : Nat) (hpos : 1 ≤ a) (hmod : a % p = 0) : p ≤ a := by sorry
