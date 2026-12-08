-- Prove2me | Theorems.hex_fe.hex_36.Thm_DominoTilingCore_domino_parity_balanced
-- name    : DominoTilingCore.domino_parity_balanced
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:43:19.686964+00:00
-- url     : https://prove2.me/theorems/fe369a33-1fdf-578d-aec4-0000e1169489
-- title:
--   Domino parity balanced: Theorem 1 (Universal 1x2 Domino Checkerboard Parity Balance):
-- statement:
--   Theorem 1 (Universal 1x2 Domino Checkerboard Parity Balance):
--       For EVERY lattice base point (x, y) in Z^2:
--         (a) Horizontal domino {(x, y), (x + 1, y)} covers one parity-0 cell and one parity-1 cell:
--               cellParity x y + cellParity (x + 1) y = 1;
--         (b) Vertical domino {(x, y), (x, y + 1)} covers one parity-0 cell and one parity-1 cell:
--               cellParity x y + cellParity x (y + 1) = 1!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DominoTilingCore.domino_parity_balanced` from `lean/DominoTilingCore.lean` (`ARR-2026-2R3DSVVJ2S9H5B1H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Integer Simultaneous Tiling, Hole-Move Repair, and Laurent Divisibility-Boosting Certificates for Dominoes Tiling a Common Figure", AIRR.SCIENCE record ARR-2026-2R3DSVVJ2S9H5B1H, https://airr.science/papers/ARR-2026-2R3DSVVJ2S9H5B1H/ (DOI: 10.5281/zenodo.24646497) â€” lean/DominoTilingCore.lean#L15-L28

import Definitions.hex_84.hex_86.Def_DominoTilingCore_9H5B1H

open DominoTilingCore

theorem DominoTilingCore.domino_parity_balanced (x y : Int) :
    cellParity x y + cellParity (x + 1) y = 1 ∧
    cellParity x y + cellParity x (y + 1) = 1 := by sorry
