-- Prove2me | Theorems.hex_f6.hex_e8.Thm_ColomboGeneralK2_Odd_OneFanWindow_right_full_endpoint
-- name    : ColomboGeneralK2.Odd.OneFanWindow.right_full_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:53:36.621516+00:00
-- url     : https://prove2.me/theorems/f6e8df57-0920-42bc-b801-a156a4849937
-- title:
--   One Fan Window: right full endpoint
-- statement:
--   A supported full right fan can occur only at its forced endpoint window.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L456-L476
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L456-L476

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

theorem ColomboGeneralK2.Odd.OneFanWindow.right_full_endpoint (W : OneFanWindow D) (hside : W.side = .right)
    (hq : W.q = m)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) : W.c = 0 ∧ W.rho = 2 * m - 1 := by sorry
