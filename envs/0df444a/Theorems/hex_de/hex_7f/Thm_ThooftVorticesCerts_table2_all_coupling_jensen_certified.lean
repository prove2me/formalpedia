-- Prove2me | Theorems.hex_de.hex_7f.Thm_ThooftVorticesCerts_table2_all_coupling_jensen_certified
-- name    : ThooftVorticesCerts.table2_all_coupling_jensen_certified
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:41:09.927134+00:00
-- url     : https://prove2.me/theorems/de7f2e33-23d4-5d9e-8c9d-2aa3508527d9
-- title:
--   Table2 all coupling jensen certified (ARR-2026-50TWRE67AJ9H78SM)
-- statement:
--   Formalized theorem `ThooftVorticesCerts.table2_all_coupling_jensen_certified` from **Exact All-Coupling 't Hooft Center-Vortex Free-Energy Bounds, Four-Line Ginibre Vortex Domination, and Constructive Electric-Flux Area Laws in d-Dimensional SU(N) Lattice Yang-Mills Theory** (`ARR-2026-50TWRE67AJ9H78SM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ThooftVorticesCerts.lean` (`ARR-2026-50TWRE67AJ9H78SM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling 't Hooft Center-Vortex Free-Energy Bounds, Four-Line Ginibre Vortex Domination, and Constructive Electric-Flux Area Laws in d-Dimensional SU(", AIRR.SCIENCE record ARR-2026-50TWRE67AJ9H78SM, https://airr.science/papers/ARR-2026-50TWRE67AJ9H78SM/ (DOI: 10.5281/zenodo.24653410) — src/lean/ThooftVorticesCerts.lean#L110-L111

import Definitions.hex_6a.hex_92.Def_ThooftVorticesCerts_9H78SM

open ThooftVorticesCerts

theorem ThooftVorticesCerts.table2_all_coupling_jensen_certified :
    (table2Rows.length == 10 && checkAllList checkJensenRow table2Rows) = true := by sorry
