-- Prove2me | Theorems.hex_f3.hex_f6.Thm_NRR_SignedInterval_coe_right
-- name    : NRR.SignedInterval.coe_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:51:36.785414+00:00
-- url     : https://prove2.me/theorems/f3f68a29-0065-444a-93a2-2c97974c1765
-- title:
--   Signed Interval: coe right
-- statement:
--   The Signed Interval construction uses the coe right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L48-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L48-L48

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval

theorem NRR.SignedInterval.coe_right : ((right : SignedInterval) : ℝ) = 1 := by sorry

attribute [defeq] NRR.SignedInterval.coe_right
