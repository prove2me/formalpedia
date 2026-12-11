-- Prove2me | Theorems.hex_e9.hex_57.Thm_HeisenbergDavenport_det2_antisymm
-- name    : HeisenbergDavenport.det2_antisymm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:59:45.171781+00:00
-- url     : https://prove2.me/theorems/e957f32c-7dcd-50d7-8c8c-237ee4429dcd
-- title:
--   Det2 antisymm (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.det2_antisymm` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L46-L49

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.det2_antisymm (u v : HElem) : det2 u v = -det2 v u := by sorry
