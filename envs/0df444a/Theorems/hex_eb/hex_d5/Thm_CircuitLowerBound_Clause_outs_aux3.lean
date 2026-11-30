-- Prove2me | Theorems.hex_eb.hex_d5.Thm_CircuitLowerBound_Clause_outs_aux3
-- name    : CircuitLowerBound.Clause.outs_aux3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T21:55:37.893556+00:00
-- url     : https://prove2.me/theorems/ebd57cb8-7430-4812-b8cc-4cb1dc280279
-- title:
--   Clause: outs aux3
-- statement:
--   The Clause construction uses the outs aux3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Clause.lean#L698-L698
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Circ/Clause.lean#L698-L698

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_54.hex_f4.Def_CircuitLowerBound_Circ_Blocks
import Definitions.hex_b5.hex_df.Def_ToTuring_Poly_Sat
import Definitions.hex_c2.hex_c4.Def_ToTuring_Poly_Words
import Mathlib.Tactic
import Definitions.hex_81.hex_5b.Def_CircuitLowerBound_Circ_Clause
set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Clause
open ENP Groundwork CircuitLowerBound.Blocks
variable {α : Type} [Enc α]

theorem CircuitLowerBound.Clause.outs_aux3 {a bt : α → ℕ} (h1 : PolyT a) (h2 : PolyT bt) : PolyT fun x => [a x + 3 + 3 * bt x] := by sorry
