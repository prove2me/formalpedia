-- Prove2me | Theorems.hex_e6.hex_d9.Thm_ColomboGeneralK2_Odd_den_gap_diagonalSupported
-- name    : ColomboGeneralK2.Odd.den_gap_diagonalSupported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:49:20.672042+00:00
-- url     : https://prove2.me/theorems/e6d91f7f-a4aa-52f8-a01a-82ad62cf4ba6
-- title:
--   Odd: den gap diagonal Supported
-- statement:
--   The Odd construction uses the den gap diagonal Supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L669-L685
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L669-L685

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.den_gap_diagonalSupported
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hsuper : ∀ t : Fin (n + 1),
      0 < A (rows t.castSucc) (cols t.succ))
    (i : Fin (n + 1))
    (hgap : (cols i.castSucc : Nat) + 1 < (cols i.succ : Nat)) :
    DiagonalSupported S ((OddPlucker.topEmb n).comp rows)
      ((OddPlucker.interiorEmb n).comp
        (insertGapOrderEmb cols i hgap)) := by sorry
