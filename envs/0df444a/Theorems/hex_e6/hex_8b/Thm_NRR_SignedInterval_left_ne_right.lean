-- Prove2me | Theorems.hex_e6.hex_8b.Thm_NRR_SignedInterval_left_ne_right
-- name    : NRR.SignedInterval.left_ne_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:52:53.197052+00:00
-- url     : https://prove2.me/theorems/e68b0ac2-1870-5763-a820-3332037c765c
-- title:
--   Signed Interval: left ne right
-- statement:
--   The Signed Interval construction uses the left ne right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L58-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L58-L62

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval

theorem NRR.SignedInterval.left_ne_right : (left : SignedInterval) ≠ right := by sorry
