-- Prove2me | Theorems.hex_ff.hex_4a.Thm_SquareMaximality_Dual_finPoint_injective
-- name    : SquareMaximality.Dual.finPoint_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:23:03.586763+00:00
-- url     : https://prove2.me/theorems/ff4aa3d0-70cb-50b1-be7a-d2b62210d58c
-- title:
--   Dual: fin Point injective
-- statement:
--   The Dual construction uses the fin Point injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L26-L31
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean#L26-L31

import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.finPoint_injective {r s : ℕ} :
    Function.Injective (finPoint (r := r) (s := s)) := by sorry
