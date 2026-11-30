-- Prove2me | Theorems.hex_e4.hex_c8.Thm_Sendov_rscale_length
-- name    : Sendov.rscale_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:02:07.357348+00:00
-- url     : https://prove2.me/theorems/e4c82420-d6f2-4683-974f-1a226285fe78
-- title:
--   Sendov: rscale length
-- statement:
--   The Sendov construction uses the rscale length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/PackBridge.lean#L277-L279
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/FiniteRange/PackBridge.lean#L277-L279

import Definitions.hex_da.hex_c3.Def_Sendov_FiniteRange_Pack
import Definitions.hex_e9.hex_ce.Def_Sendov_FiniteRange_Recurrence
import Definitions.hex_c8.hex_8b.Def_Sendov_FiniteRange_PackBridge
set_option autoImplicit false
open Sendov

theorem Sendov.rscale_length (g : List ℤ) (r : List (List ℤ)) :
    (rscale g r).length = r.length := by sorry
