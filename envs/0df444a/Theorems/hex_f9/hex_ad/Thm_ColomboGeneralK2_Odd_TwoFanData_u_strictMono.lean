-- Prove2me | Theorems.hex_f9.hex_ad.Thm_ColomboGeneralK2_Odd_TwoFanData_u_strictMono
-- name    : ColomboGeneralK2.Odd.TwoFanData.u_strictMono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:44:14.679148+00:00
-- url     : https://prove2.me/theorems/f9adae21-8557-5f8e-bff2-311430f1c9cf
-- title:
--   Two Fan Data: u strict Mono
-- statement:
--   The labelled right knots are strictly increasing.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanData.lean#L129-L132
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanData.lean#L129-L132

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.TwoFanData.u_strictMono {m : Nat} (D : TwoFanData m) :
    StrictMono D.u := by sorry
