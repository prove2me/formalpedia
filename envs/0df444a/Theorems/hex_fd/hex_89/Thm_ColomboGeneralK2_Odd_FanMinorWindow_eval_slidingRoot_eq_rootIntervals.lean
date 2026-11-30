-- Prove2me | Theorems.hex_fd.hex_89.Thm_ColomboGeneralK2_Odd_FanMinorWindow_eval_slidingRoot_eq_rootIntervals
-- name    : ColomboGeneralK2.Odd.FanMinorWindow.eval_slidingRoot_eq_rootIntervals
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:58.16559+00:00
-- url     : https://prove2.me/theorems/fd89b814-bf88-5a50-b7a5-7f38c5380a73
-- title:
--   Fan Minor Window: eval sliding Root eq root Intervals
-- statement:
--   The Fan Minor Window construction uses the eval sliding Root eq root Intervals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L165-L178
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanSmallSeam.lean#L165-L178

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.FanMinorWindow.eval_slidingRoot_eq_rootIntervals (W : FanMinorWindow D)
    (v : Fin W.q) (y : ℝ) :
    (OddSlidingRootBasis.slidingRoot W.q W.seamA W.seamB v).eval y =
      (∏ k ∈ Ico (m - 1) (m - 1 + (v : Nat)), (y - W.seamKnot k)) *
        ∏ k ∈ Ico ((v : Nat) + 1) W.q, (y - W.seamKnot k) := by sorry
