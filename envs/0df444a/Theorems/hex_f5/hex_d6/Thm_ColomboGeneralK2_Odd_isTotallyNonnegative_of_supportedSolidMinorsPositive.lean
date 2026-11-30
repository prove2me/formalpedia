-- Prove2me | Theorems.hex_f5.hex_d6.Thm_ColomboGeneralK2_Odd_isTotallyNonnegative_of_supportedSolidMinorsPositive
-- name    : ColomboGeneralK2.Odd.isTotallyNonnegative_of_supportedSolidMinorsPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:51.285121+00:00
-- url     : https://prove2.me/theorems/f5d65ef5-e9d8-550d-a2e3-e04f25c0f061
-- title:
--   Odd: is Totally Nonnegative of supported Solid Minors Positive
-- statement:
--   Generalized staircase--Fekete recognition: positive supported solid
--   minors promote to total nonnegativity.  Unsupported minors vanish by the Hall
--   obstruction, while supported minors are strictly positive by the theorem
--   above.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1313-L1321
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1313-L1321

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.isTotallyNonnegative_of_supportedSolidMinorsPositive
    {r c : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (hsolid : SupportedSolidMinorsPositive S) :
    IsTotallyNonnegative A := by sorry
