-- Prove2me | Theorems.hex_ff.hex_26.Thm_Groundwork_Prog_Count_wF_polyT
-- name    : Groundwork.Prog.Count.wF_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T20:19:17.484253+00:00
-- url     : https://prove2.me/theorems/ff264d5b-6a43-47ce-986a-62e4e9d04e45
-- title:
--   Count: w F poly T
-- statement:
--   The weight of a group of clauses at a state word is polynomial-time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Poly/Count.lean#L60-L60
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/machines/ToTuring/Poly/Count.lean#L60-L60

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_86.hex_b4.Def_ToTuring_Poly_Spec
import Definitions.hex_19.hex_0b.Def_ToTuring_Poly_IsPoly
import Definitions.hex_24.hex_a5.Def_ToTuring_Lib_List3
import Definitions.hex_04.hex_b7.Def_StepMachines_Prog_Count
import Definitions.hex_3e.hex_d1.Def_ToTuring_Poly_Count
set_option autoImplicit false
section
section
open Groundwork Groundwork.Prog Groundwork.Prog.Count
variable {α : Type} [Enc α] (g k : ℕ)

theorem Groundwork.Prog.Count.wF_polyT : PolyT (wF g k) := by sorry
