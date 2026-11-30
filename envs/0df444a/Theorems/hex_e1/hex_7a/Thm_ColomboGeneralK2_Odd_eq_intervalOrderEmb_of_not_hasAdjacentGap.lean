-- Prove2me | Theorems.hex_e1.hex_7a.Thm_ColomboGeneralK2_Odd_eq_intervalOrderEmb_of_not_hasAdjacentGap
-- name    : ColomboGeneralK2.Odd.eq_intervalOrderEmb_of_not_hasAdjacentGap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:40:48.595652+00:00
-- url     : https://prove2.me/theorems/e17ad555-f73d-5e61-8431-eeed59197fc2
-- title:
--   Odd: eq interval Order Emb of not has Adjacent Gap
-- statement:
--   If an increasing nonempty selection has no adjacent gap, it is literally
--   one of the consecutive embeddings used by `SupportedSolidMinorsPositive`.
--   This is the exact bridge from the dispersion-zero induction case to the
--   solid-minor hypothesis.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1149-L1181
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L1149-L1181

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.eq_intervalOrderEmb_of_not_hasAdjacentGap {k n : Nat}
    (e : Fin (k + 1) ↪o Fin n) (hgap : ¬ HasAdjacentGap e) :
    ∃ (start : Nat) (h : start + (k + 1) ≤ n),
      e = intervalOrderEmb start h := by sorry
