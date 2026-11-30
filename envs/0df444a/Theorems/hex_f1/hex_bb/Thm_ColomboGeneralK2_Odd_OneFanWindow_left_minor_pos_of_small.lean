-- Prove2me | Theorems.hex_f1.hex_bb.Thm_ColomboGeneralK2_Odd_OneFanWindow_left_minor_pos_of_small
-- name    : ColomboGeneralK2.Odd.OneFanWindow.left_minor_pos_of_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:46:03.701399+00:00
-- url     : https://prove2.me/theorems/f1bbddf2-a5a2-4dbb-ba35-1d6a5c8cc0d5
-- title:
--   One Fan Window: left minor pos of small
-- statement:
--   Strict positivity of every supported nonempty left-only solid minor of
--   order at most `m - 1`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L660-L675
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L660-L675

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.OneFanWindow.left_minor_pos_of_small (W : OneFanWindow D)
    (hside : W.side = .left) (_hqpos : 0 < W.q) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) : 0 < W.minor := by sorry
