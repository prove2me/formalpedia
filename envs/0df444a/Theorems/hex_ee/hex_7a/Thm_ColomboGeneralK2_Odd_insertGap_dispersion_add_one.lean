-- Prove2me | Theorems.hex_ee.hex_7a.Thm_ColomboGeneralK2_Odd_insertGap_dispersion_add_one
-- name    : ColomboGeneralK2.Odd.insertGap_dispersion_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:29:49.143521+00:00
-- url     : https://prove2.me/theorems/ee7a2308-c10a-5e47-8652-69b96e16fc3e
-- title:
--   Odd: insert Gap dispersion add one
-- statement:
--   Filling the first missing value in an internal adjacent gap decreases
--   dispersion by exactly one.  The inserted slot is neither endpoint, so the
--   span is unchanged while the selected order increases by one.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L292-L318
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L292-L318

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.insertGap_dispersion_add_one {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) (i : Fin k)
    (hgap : (e i.castSucc : Nat) + 1 < (e i.succ : Nat)) :
    embeddingDispersion (insertGapOrderEmb e i hgap) + 1 =
      embeddingDispersion e := by sorry
