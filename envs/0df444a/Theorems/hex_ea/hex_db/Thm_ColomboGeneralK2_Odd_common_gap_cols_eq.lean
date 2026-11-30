-- Prove2me | Theorems.hex_ea.hex_db.Thm_ColomboGeneralK2_Odd_common_gap_cols_eq
-- name    : ColomboGeneralK2.Odd.common_gap_cols_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:40:35.550983+00:00
-- url     : https://prove2.me/theorems/eadb40a9-1236-4c3f-b48a-92501fdb9778
-- title:
--   Odd: common gap cols eq
-- statement:
--   The Odd construction uses the common gap cols eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L509-L518
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L509-L518

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.common_gap_cols_eq {c n : Nat}
    (cols : Fin (n + 2) ↪o Fin c) (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat)) :
    (OddPlucker.commonColEmb (gapSlot i)).comp (insertGapOrderEmb cols i hgap) =
      (OddPlucker.middleEmb n).comp cols := by sorry
