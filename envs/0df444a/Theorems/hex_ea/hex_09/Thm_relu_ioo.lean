-- Prove2me | Theorems.hex_ea.hex_09.Thm_relu_ioo
-- name    : relu_ioo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:23:29.088464+00:00
-- url     : https://prove2.me/theorems/ea094140-cc04-4cc0-a8d8-f73014b4ced9
-- title:
--   relu ioo: relu ioo
-- statement:
--   The relu ioo construction uses the relu ioo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L463-L595
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/ClassifyInterval.lean#L463-L595

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set

theorem relu_ioo (a b : Real) :
  (relu '' (Set.Ioo a b) = Set.Ioo (relu a) (relu b)) ∨
  (relu '' (Set.Ioo a b) = Set.Ico 0 (relu b)) ∨
  (relu '' (Set.Ioo a b) = { 0 }) ∨
  (relu '' (Set.Ioo a b) = ∅) := by sorry
