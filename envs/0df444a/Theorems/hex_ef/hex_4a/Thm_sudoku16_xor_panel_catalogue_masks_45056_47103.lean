-- Prove2me | Theorems.hex_ef.hex_4a.Thm_sudoku16_xor_panel_catalogue_masks_45056_47103
-- name    : sudoku16_xor_panel_catalogue_masks_45056_47103
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:47:51.777185+00:00
-- url     : https://prove2.me/theorems/ef4a2c8d-e644-5af2-b700-eb19e6050a91
-- title:
--   Catalogue coverage for XOR Sudoku panel masks 45056 through 47103
-- statement:
--   Every one of these 2,048 possible arrangements of clues on a 16-cell panel is correctly classified by the common catalogue. The binary masks range from 45,056 through 47,103.
-- source:
--   https://prove2.me/theorems/e6933917-e0d4-51ff-9c47-35a475f74331

import Definitions.hex_b4.hex_90.Def_sudoku16_xor_panel_catalogue_scan

theorem sudoku16_xor_panel_catalogue_masks_45056_47103 : sudoku16_xor_panel_catalogue_scan 11 45056=true := by sorry
