-- Prove2me | Theorems.hex_de.hex_2d.Thm_interpolate_constant_apply
-- name    : interpolate_constant_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:21:23.720318+00:00
-- url     : https://prove2.me/theorems/de2d505e-c1a7-5e74-a4a8-f50b74dd542f
-- title:
--   interpolate constant apply: interpolate constant apply
-- statement:
--   The interpolate constant apply construction uses the interpolate constant apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/interpolate.lean#L65-L69
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/interpolate.lean#L65-L69

import Definitions.hex_4d.hex_06.Def_Lean4_dipath
import Definitions.hex_81.hex_fb.Def_Lean4_dTop
import Definitions.hex_87.hex_84.Def_Lean4_interpolate
set_option autoImplicit true
open scoped unitInterval
universe u
variable (f g : C(I, I))

theorem interpolate_constant_apply (t v : I) (hf : f t = v) (hg : g t = v) :
    ∀ x, interpolate f g (x, t) = v := by sorry
