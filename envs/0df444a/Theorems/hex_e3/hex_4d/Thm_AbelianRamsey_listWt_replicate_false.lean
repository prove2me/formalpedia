-- Prove2me | Theorems.hex_e3.hex_4d.Thm_AbelianRamsey_listWt_replicate_false
-- name    : AbelianRamsey.listWt_replicate_false
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:20:07.690628+00:00
-- url     : https://prove2.me/theorems/e34d3990-ccf1-5428-8a7e-b9f9e2e12292
-- title:
--   List Wt replicate false (ARR-2026-13X6JRZ7N49RGA7E)
-- statement:
--   Formalized theorem `AbelianRamsey.listWt_replicate_false` from **Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime Cubic Separation** (`ARR-2026-13X6JRZ7N49RGA7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L396-L402

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.listWt_replicate_false (n : Nat) : listWt (List.replicate n false) = 0 := by sorry
