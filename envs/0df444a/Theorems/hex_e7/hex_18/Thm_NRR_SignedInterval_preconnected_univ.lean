-- Prove2me | Theorems.hex_e7.hex_18.Thm_NRR_SignedInterval_preconnected_univ
-- name    : NRR.SignedInterval.preconnected_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:53:55.590529+00:00
-- url     : https://prove2.me/theorems/e7186bad-1053-5b34-98db-3fd8ec044811
-- title:
--   Signed Interval: preconnected univ
-- statement:
--   The whole signed interval is preconnected.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L76-L77
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Multivalued/SignedInterval.lean#L76-L77

import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
set_option autoImplicit true
open NRR
open NRR.SignedInterval

theorem NRR.SignedInterval.preconnected_univ : IsPreconnected (Set.univ : Set SignedInterval) := by sorry
