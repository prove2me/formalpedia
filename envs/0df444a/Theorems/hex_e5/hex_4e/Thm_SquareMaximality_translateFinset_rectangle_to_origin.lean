-- Prove2me | Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
-- name    : SquareMaximality.translateFinset_rectangle_to_origin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:00:29.317365+00:00
-- url     : https://prove2.me/theorems/e54e36b2-9e86-5202-a39d-dd9a7d9e4402
-- title:
--   Square Maximality: translate Finset rectangle to origin
-- statement:
--   Translating a rectangle by the negative of its base point places it at
--   the origin.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Normalization.lean#L42-L46
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Normalization.lean#L42-L46

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.translateFinset_rectangle_to_origin (a b : ℤ) (r s : ℕ) :
    translateFinset (-a) (-b) (rectangle a b r s) =
      rectangle 0 0 r s := by sorry
