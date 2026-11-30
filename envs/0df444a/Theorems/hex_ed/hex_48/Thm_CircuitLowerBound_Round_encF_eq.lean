-- Prove2me | Theorems.hex_ed.hex_48.Thm_CircuitLowerBound_Round_encF_eq
-- name    : CircuitLowerBound.Round.encF_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T21:59:00.733293+00:00
-- url     : https://prove2.me/theorems/ed484c6a-959e-4e2c-8b64-99a4081201da
-- title:
--   Round: enc F eq
-- statement:
--   Under a pad that is at least as long as every variable is large, the code is not cut off.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/ENP/Round.lean#L205-L211
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/ENP/Round.lean#L205-L211

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bb.hex_c5.Def_CircuitLowerBound_InterfacesPolyT
import Definitions.hex_28.hex_a2.Def_PaddedDescent_Pad
import Definitions.hex_61.hex_35.Def_ToTuring_Poly_Decode
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
import Definitions.hex_ef.hex_a9.Def_ToTuring_Lib_Unary
import Mathlib.Tactic
import Definitions.hex_9a.hex_eb.Def_CircuitLowerBound_ENP_Round
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
attribute [local fun_prop] Groundwork.PolyT.length


set_option autoImplicit false
section
section
open CircuitLowerBound
open ENP Groundwork
open CircuitLowerBound.Round

theorem CircuitLowerBound.Round.encF_eq {pad : List Unit} {φ : Cnf} (h : ∀ C ∈ φ, ∀ l ∈ C, l.1 ≤ pad.length) : encF pad φ = encCnf φ := by sorry
