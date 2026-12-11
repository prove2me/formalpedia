-- Prove2me | Theorems.hex_df.hex_54.Thm_HeisenbergDavenport_s1Word_length
-- name    : HeisenbergDavenport.s1Word_length
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:01:33.247436+00:00
-- url     : https://prove2.me/theorems/df54eed6-2668-5cf1-9729-374027387c0e
-- title:
--   S1 Word length (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.s1Word_length` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L359-L363

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.s1Word_length (k : Nat) (hk : 1 ≤ k) :
    (s1Word k).length = 3 * (2 * k + 1) - 1 := by sorry
