-- Prove2me | Theorems.hex_dd.hex_34.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_alpha
-- name    : ColomboGeneralK2.Odd.TwoFanData.openKnot_alpha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:43:03.857852+00:00
-- url     : https://prove2.me/theorems/dd34a47f-2a2f-59a3-aef3-1b44761bf5b6
-- title:
--   Two Fan Data: open Knot alpha
-- statement:
--   A left sample knot is the open knot at its merge rank.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L84-L86
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanKnotOrder.lean#L84-L86

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanData
variable {m : Nat} (D : TwoFanData m)

theorem ColomboGeneralK2.Odd.TwoFanData.openKnot_alpha (j : Fin m) :
    D.openKnot (D.mergeOpenIndex (D.alpha j)) = D.s j := by sorry
