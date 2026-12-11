-- Prove2me | Theorems.hex_ea.hex_d2.Thm_HeisenbergDavenport_hpow_p_eq_one
-- name    : HeisenbergDavenport.hpow_p_eq_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:01:57.307487+00:00
-- url     : https://prove2.me/theorems/ead23574-6f41-5f39-a7d6-60d351937f24
-- title:
--   Hpow p eq one (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.hpow_p_eq_one` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L138-L143

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.hpow_p_eq_one (k : Nat) (g : HElem) :
    HEqMod k (hpow k g (2 * k + 1)) hone := by sorry
