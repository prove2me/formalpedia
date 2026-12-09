-- Prove2me | Theorems.hex_f5.hex_ff.Thm_YangMillsClassGapCore_su2Casimir4_strict_mono
-- name    : YangMillsClassGapCore.su2Casimir4_strict_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:27:38.676732+00:00
-- url     : https://prove2.me/theorems/f5ff8288-09b9-532d-99c7-0f5e1894a63f
-- title:
--   Su2 Casimir4 strict mono (ARR-2026-7D2BBEC8MJ8BM80S)
-- statement:
--   Formalized theorem `YangMillsClassGapCore.su2Casimir4_strict_mono` from **Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills** (`ARR-2026-7D2BBEC8MJ8BM80S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L353-L359

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.su2Casimir4_strict_mono {m n : Nat} (h : m < n) :
    su2Casimir4 m < su2Casimir4 n := by sorry
