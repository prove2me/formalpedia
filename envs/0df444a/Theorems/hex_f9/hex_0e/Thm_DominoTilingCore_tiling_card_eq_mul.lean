-- Prove2me | Theorems.hex_f9.hex_0e.Thm_DominoTilingCore_tiling_card_eq_mul
-- name    : DominoTilingCore.tiling_card_eq_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:43:31.05937+00:00
-- url     : https://prove2.me/theorems/f90ea0c1-70ff-5fc5-a606-6caad4cb7824
-- title:
--   Tiling card eq mul (ARR-2026-2R3DSVVJ2S9H5B1H)
-- statement:
--   Formalized theorem `DominoTilingCore.tiling_card_eq_mul` from **Machine-Checked Exact-Integer Simultaneous Tiling, Hole-Move Repair, and Laurent Divisibility-Boosting Certificates for Dominoes Tiling a Common Figure** (`ARR-2026-2R3DSVVJ2S9H5B1H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DominoTilingCore.lean` (`ARR-2026-2R3DSVVJ2S9H5B1H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Integer Simultaneous Tiling, Hole-Move Repair, and Laurent Divisibility-Boosting Certificates for Dominoes Tiling a Common Figure", AIRR.SCIENCE record ARR-2026-2R3DSVVJ2S9H5B1H, https://airr.science/papers/ARR-2026-2R3DSVVJ2S9H5B1H/ (DOI: 10.5281/zenodo.24646497) â€” lean/DominoTilingCore.lean#L37-L42

import Definitions.hex_84.hex_86.Def_DominoTilingCore_9H5B1H

open DominoTilingCore

theorem DominoTilingCore.tiling_card_eq_mul (m d : Nat) : sumConst m d = m * d := by sorry
