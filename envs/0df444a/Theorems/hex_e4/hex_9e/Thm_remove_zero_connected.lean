-- Prove2me | Theorems.hex_e4.hex_9e.Thm_remove_zero_connected
-- name    : remove_zero_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:23:39.494872+00:00
-- url     : https://prove2.me/theorems/e49efbb1-1fd3-4d91-adc7-c1506bf18bf7
-- title:
--   remove zero connected: remove zero connected
-- statement:
--   The remove zero connected construction uses the remove zero connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L801-L900
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L801-L900

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem remove_zero_connected (U : Set NNReal) (h0 : 0 ∈ U) (hu : IsOpen U) (hc : IsConnected U) :
  IsConnected (U \ {0}) := by sorry
