-- Prove2me | Theorems.hex_f3.hex_68.Thm_IChart_connected_source
-- name    : IChart.connected_source
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:31:11.705827+00:00
-- url     : https://prove2.me/theorems/f3683185-6d0b-585e-a7ae-59b0e41f9023
-- title:
--   IChart: connected source
-- statement:
--   The IChart construction uses the connected source property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Charts.lean#L81-L89
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Charts.lean#L81-L89

import Mathlib
import Definitions.hex_76.hex_84.Def_OneMfld_PartialHomeomorphHelpers
import Definitions.hex_b4.hex_cd.Def_OneMfld_Charts
set_option autoImplicit true
variable
  {M : Type*}
  [TopologicalSpace M]

theorem IChart.connected_source (a : IChart M) (h : a.source.Nonempty) :
    IsConnected a.source := by sorry
