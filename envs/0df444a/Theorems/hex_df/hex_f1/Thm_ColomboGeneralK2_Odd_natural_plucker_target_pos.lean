-- Prove2me | Theorems.hex_df.hex_f1.Thm_ColomboGeneralK2_Odd_natural_plucker_target_pos
-- name    : ColomboGeneralK2.Odd.natural_plucker_target_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:30:32.572664+00:00
-- url     : https://prove2.me/theorems/dff179cd-43ca-471e-8a85-bc6541db2b7b
-- title:
--   Odd: natural plucker target pos
-- statement:
--   Subtraction-free positivity propagation for the fully natural-order
--   Pluecker frame.  The two cross factors need only be nonnegative; in the
--   staircase induction each is either structurally zero or positive at a
--   strictly smaller order/dispersion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L387-L402
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddStaircasePromotion.lean#L387-L402

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_84.hex_36.Thm_ColomboGeneralK2_OddPlucker_natural_plucker_target_pos

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd

theorem ColomboGeneralK2.Odd.natural_plucker_target_pos {n : Nat}
    (X : Matrix (Fin (n + 2)) (Fin (n + 3)) ℝ)
    (p : Fin (n + 3)) (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2))
    (hD : (X.submatrix (OddPlucker.middleEmb n)
      (OddPlucker.commonColEmb p)).det ≠ 0)
    (hden : 0 < OddPlucker.denMinor X)
    (hsmall : 0 < OddPlucker.smallJOneMinor X p hpLast)
    (hbig : 0 < OddPlucker.bigPJLastMinor X)
    (hcrossSmall : 0 ≤ OddPlucker.smallJLastMinor X p)
    (hcrossBig : 0 ≤ OddPlucker.bigJOnePMinor X) :
    0 < OddPlucker.targetMinor X p := by sorry
