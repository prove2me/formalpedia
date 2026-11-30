-- Prove2me | Theorems.hex_ee.hex_b1.Thm_CircuitLowerBound_Form_check_polyT
-- name    : CircuitLowerBound.Form.check_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:59:39.827414+00:00
-- url     : https://prove2.me/theorems/eeb11dd0-371e-4510-bf1e-7133a0762931
-- title:
--   Form: check poly T
-- statement:
--   The Form construction uses the check poly T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Form.lean#L492-L496
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Form.lean#L492-L496

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bb.hex_c5.Def_CircuitLowerBound_InterfacesPolyT
import Definitions.hex_06.hex_23.Def_ToTuring_Lib_Int
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Definitions.hex_b1.hex_a5.Def_ToTuring_Lib_List2
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
import Definitions.hex_5c.hex_1b.Def_ToTuring_Lib_Nat1b
import Mathlib.Tactic
import Definitions.hex_82.hex_01.Def_CircuitLowerBound_Circ_Form
set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork
open CircuitLowerBound.Form
variable {α : Type} [Enc α]

theorem CircuitLowerBound.Form.check_polyT {L N : α → ℕ} {G C : α → List GateD} {o : α → List ℕ} (hL : PolyT L) (hN : PolyT N) (hG : PolyT G) (ho : PolyT o)
    (hC : PolyT C) : PolyT fun x => check (L x) (N x) (G x) (o x) (C x) := by sorry
