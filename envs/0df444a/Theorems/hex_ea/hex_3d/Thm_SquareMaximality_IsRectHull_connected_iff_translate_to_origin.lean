-- Prove2me | Theorems.hex_ea.hex_3d.Thm_SquareMaximality_IsRectHull_connected_iff_translate_to_origin
-- name    : SquareMaximality.IsRectHull.connected_iff_translate_to_origin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:00:42.035348+00:00
-- url     : https://prove2.me/theorems/ea3d3abe-ea09-5269-9090-542f9eba80fd
-- title:
--   Is Rect Hull: connected iff translate to origin
-- statement:
--   A hull and its normalization have connected induced grids
--   simultaneously.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Normalization.lean#L84-L89
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Normalization.lean#L84-L89

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.IsRectHull.connected_iff_translate_to_origin
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (_hHull : IsRectHull S a b r s) :
    (inducedGrid S).Connected ↔
      (inducedGrid (translateFinset (-a) (-b) S)).Connected := by sorry
