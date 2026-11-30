-- Prove2me | Theorems.hex_e3.hex_3d.Thm_ColomboGeneralK2_Odd_pairedSplitNonnegative_critical
-- name    : ColomboGeneralK2.Odd.pairedSplitNonnegative_critical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:19:23.649713+00:00
-- url     : https://prove2.me/theorems/e33d0625-bc99-5745-8878-9c1b4e0361f4
-- title:
--   Odd: paired Split Nonnegative critical
-- statement:
--   The paired split determinant is nonnegative at the critical degree
--   `m - 2` for every `m ≥ 2`.  The exceptional degree-zero case `m = 2` is
--   handled directly; every larger size uses the two-fan/Marsden construction and
--   the cross-family tie limit.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMainTheorem.lean#L23-L31
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddMainTheorem.lean#L23-L31

import Definitions.hex_7d.hex_3f.Def_ColomboGeneralK2_OddCriticalSplit
import Definitions.hex_44.hex_9a.Def_ColomboGeneralK2_OddDegreeZeroBoundary
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Definitions.hex_27.hex_e4.Def_ColomboGeneralK2_OddMVP1Endgame
import Definitions.hex_f1.hex_6f.Def_ColomboGeneralK2_OddMainTheorem
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.pairedSplitNonnegative_critical {m : Nat} (hm : 2 ≤ m)
    {x : Fin (2 * m) → Real} (hx : StrictMono x) :
    PairedSplitNonnegative (m - 2) x := by sorry
