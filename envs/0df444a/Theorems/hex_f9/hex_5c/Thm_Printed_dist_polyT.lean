-- Prove2me | Theorems.hex_f9.hex_5c.Thm_Printed_dist_polyT
-- name    : Printed.dist_polyT
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T05:43:08.412522+00:00
-- url     : https://prove2.me/theorems/f95c0ee7-c9b4-4eac-87ad-0f8efdd17cb4
-- title:
--   Printed: dist poly T
-- statement:
--   (c, x or y) ↦ (c, x) or (c, y) is polynomial-time.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Printed/HandOver.lean#L42-L44
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/threesat/Printed/HandOver.lean#L42-L44

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_70.hex_ac.Def_Printed_Programs
import Definitions.hex_1a.hex_bb.Def_QueryMachines_Poly
import Mathlib.Tactic
import Definitions.hex_25.hex_85.Def_Printed_HandOver
set_option autoImplicit false
section
section
open Printed
open Groundwork Groundwork.Prog Eight.SecNetworks QueryMachines
variable {Q A C : Type}

theorem Printed.dist_polyT [Enc C] {X Y : Type} [Enc X] [Enc Y] : PolyT (dist : C × (X ⊕ Y) → (C × X) ⊕ (C × Y)) := by sorry
