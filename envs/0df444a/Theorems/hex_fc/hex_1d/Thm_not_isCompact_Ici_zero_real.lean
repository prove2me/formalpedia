-- Prove2me | Theorems.hex_fc.hex_1d.Thm_not_isCompact_Ici_zero_real
-- name    : not_isCompact_Ici_zero_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:35:03.336745+00:00
-- url     : https://prove2.me/theorems/fc1d3dc5-1f8a-437d-9664-af4343e75e34
-- title:
--   not is Compact Ici zero real: not is Compact Ici zero real
-- statement:
--   `[0, ∞) ⊆ ℝ` is not compact.
--
--   Source: https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Noncompact.lean#L6-L51
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/Noncompact.lean#L6-L51

import Mathlib
import Definitions.hex_61.hex_e4.Def_OneMfld_Noncompact
set_option autoImplicit true
open Set

theorem not_isCompact_Ici_zero_real : ¬ IsCompact (Ici (0 : ℝ)) := by sorry
