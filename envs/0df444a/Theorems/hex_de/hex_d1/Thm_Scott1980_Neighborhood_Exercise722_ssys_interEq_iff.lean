-- Prove2me | Theorems.hex_de.hex_d1.Thm_Scott1980_Neighborhood_Exercise722_ssys_interEq_iff
-- name    : Scott1980.Neighborhood.Exercise722.ssys_interEq_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:36.440342+00:00
-- url     : https://prove2.me/theorems/ded1b80b-7557-5a68-8abd-a437d117ce4d
-- title:
--   Exercise722: ssys inter Eq iff
-- statement:
--   The Exercise722 construction uses the ssys inter Eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L857-L860
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L857-L860

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_03.hex_fd.Def_Scott1980_Neighborhood_Exercise722Presentation
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open Set Domain.Recursive
set_option maxHeartbeats 5000000

theorem Scott1980.Neighborhood.Exercise722.ssys_interEq_iff (n m k : ℕ) :
    SsysX n ∩ SsysX m = SsysX k ↔
      denote (.cap (safeDecodeActive n) (safeDecodeActive m)) = denote (safeDecodeActive k) := by sorry
