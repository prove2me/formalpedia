-- Prove2me | Theorems.hex_ef.hex_93.Thm_ColomboGeneralK2_Odd_matrixMinor_pos_of_supported_cross_zero
-- name    : ColomboGeneralK2.Odd.matrixMinor_pos_of_supported_cross_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:48:38.921225+00:00
-- url     : https://prove2.me/theorems/ef938884-3605-5c4c-83cc-18cb535bbd07
-- title:
--   Odd: matrix Minor pos of supported cross zero
-- statement:
--   Positivity propagation across the northeast-shadow split.  Its inputs
--   are only the signs of the two exact lower-order factors produced above; in a
--   strong induction these are the two strictly smaller-order hypotheses.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L166-L181
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L166-L181

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.matrixMinor_pos_of_supported_cross_zero
    {r c a b : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin ((a + 1) + (b + 1)) ↪o Fin r)
    (cols : Fin ((a + 1) + (b + 1)) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hcross : A
      (rows (Fin.castAdd (b + 1) (Fin.last a)))
      (cols (Fin.natAdd (a + 1) (0 : Fin (b + 1)))) = 0)
    (hprefix : 0 < matrixMinor A
      (prefixOrderEmb rows) (prefixOrderEmb cols))
    (hsuffix : 0 < matrixMinor A
      (suffixOrderEmb rows) (suffixOrderEmb cols)) :
    0 < matrixMinor A rows cols := by sorry
