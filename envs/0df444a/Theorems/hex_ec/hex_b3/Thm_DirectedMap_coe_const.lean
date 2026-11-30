-- Prove2me | Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
-- name    : DirectedMap.coe_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:14:15.633131+00:00
-- url     : https://prove2.me/theorems/ecb3dd5c-92df-534c-a103-3526f2a017e2
-- title:
--   Directed Map: coe const
-- statement:
--   The Directed Map construction uses the coe const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L84-L84
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/directed_map.lean#L84-L84

import Definitions.hex_f9.hex_66.Def_Lean4_directed_space
import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
set_option autoImplicit true
variable {α β γ δ : Type*} [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
open DirectedMap
variable (α)

theorem DirectedMap.coe_const (b : β) : ⇑(const α b) = Function.const α b := by sorry

attribute [defeq] DirectedMap.coe_const
