-- Prove2me | Theorems.hex_e5.hex_e3.Thm_NRR_SignedInterval_coe_left
-- name    : NRR.SignedInterval.coe_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:49:49.751474+00:00
-- url     : https://prove2.me/theorems/e5e38dae-a156-5e22-b42d-28c403b6df05
-- title:
--   Signed Interval: coe left
-- statement:
--   The Signed Interval construction uses the coe left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L46-L46
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L46-L46

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval

theorem NRR.SignedInterval.coe_left : ((left : SignedInterval) : ℝ) = -1 := by sorry

attribute [defeq] NRR.SignedInterval.coe_left
