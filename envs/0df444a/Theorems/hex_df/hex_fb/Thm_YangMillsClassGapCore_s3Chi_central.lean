-- Prove2me | Theorems.hex_df.hex_fb.Thm_YangMillsClassGapCore_s3Chi_central
-- name    : YangMillsClassGapCore.s3Chi_central
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T20:28:18.77706+00:00
-- url     : https://prove2.me/theorems/dffb2ee0-2e33-570e-a3af-cc2faeb27cac
-- title:
--   S3 Chi central (ARR-2026-7D2BBEC8MJ8BM80S)
-- statement:
--   Formalized theorem `YangMillsClassGapCore.s3Chi_central` from **Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills** (`ARR-2026-7D2BBEC8MJ8BM80S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/YangMillsClassGapCore.lean` (`ARR-2026-7D2BBEC8MJ8BM80S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cellulation-Independent Boundary Gauge Averaging and Sharp Class-Sector Gaps in Two-Dimensional Yang--Mills", AIRR.SCIENCE record ARR-2026-7D2BBEC8MJ8BM80S, https://airr.science/papers/ARR-2026-7D2BBEC8MJ8BM80S/ (DOI: 10.5281/zenodo.24652460) â€” lean/YangMillsClassGapCore.lean#L562-L564

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem YangMillsClassGapCore.s3Chi_central (i : S3Irrep) (u q : S3) :
    s3Chi i (conj s3Group u q) = s3Chi i q := by sorry
