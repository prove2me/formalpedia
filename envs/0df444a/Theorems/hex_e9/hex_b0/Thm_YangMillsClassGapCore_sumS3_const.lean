-- Prove2me | Theorems.hex_e9.hex_b0.Thm_YangMillsClassGapCore_sumS3_const
-- name    : YangMillsClassGapCore.sumS3_const
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:29:00.036388+00:00
-- url     : https://prove2.me/theorems/e9b073d2-f7d8-5406-aa67-ebc91330e7b4
-- title:
--   Sum S3 const (ARR-2026-7D2BBEC8MJ8BM80S)
-- statement:
--   Formalized theorem `YangMillsClassGapCore.sumS3_const` from **Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills** (`ARR-2026-7D2BBEC8MJ8BM80S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L610-L613

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.sumS3_const (c : Int) : sumS3 (fun _ => c) = 6 * c := by sorry
