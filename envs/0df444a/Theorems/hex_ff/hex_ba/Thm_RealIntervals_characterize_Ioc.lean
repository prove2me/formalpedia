-- Prove2me | Theorems.hex_ff.hex_ba.Thm_RealIntervals_characterize_Ioc
-- name    : RealIntervals.characterize_Ioc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:33:48.581234+00:00
-- url     : https://prove2.me/theorems/ffba1a07-0732-4efa-bb2a-222e1333bbeb
-- title:
--   Real Intervals: characterize Ioc
-- statement:
--   The Real Intervals construction uses the characterize Ioc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L136-L147
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean#L136-L147

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
set_option autoImplicit true
open Set
open RealIntervals

theorem RealIntervals.characterize_Ioc {X : Set ℝ} (conn : IsConnected X) {infX supX : ℝ}
    (inf_lt_sup : infX < supX)
    (h_infX : IsGLB X infX) (h_supX : IsLUB X supX)
    (infX_X : infX ∉ X) (supX_X : supX ∈ X)
    : X = Ioc infX supX := by sorry
