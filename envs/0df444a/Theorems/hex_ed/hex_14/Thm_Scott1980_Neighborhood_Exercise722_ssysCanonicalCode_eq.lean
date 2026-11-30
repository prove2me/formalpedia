-- Prove2me | Theorems.hex_ed.hex_14.Thm_Scott1980_Neighborhood_Exercise722_ssysCanonicalCode_eq
-- name    : Scott1980.Neighborhood.Exercise722.ssysCanonicalCode_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:34.018436+00:00
-- url     : https://prove2.me/theorems/ed14925a-3f79-513c-bb3e-7357f91776af
-- title:
--   Exercise722: ssys Canonical Code eq
-- statement:
--   The Exercise722 construction uses the ssys Canonical Code eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L816-L837
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L816-L837

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_03.hex_fd.Def_Scott1980_Neighborhood_Exercise722Presentation
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open Set Domain.Recursive
set_option maxHeartbeats 5000000

theorem Scott1980.Neighborhood.Exercise722.ssysCanonicalCode_eq (n : ℕ) : ssysCanonicalCode n = SExpr.encode (safeDecodeActive n) := by sorry
