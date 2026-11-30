-- Prove2me | Theorems.hex_e9.hex_a7.Thm_ExplicitCost_inP_groupingInput
-- name    : ExplicitCost.inP_groupingInput
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T06:08:01.42683+00:00
-- url     : https://prove2.me/theorems/e9a7a69f-bd07-4cea-bd8c-1e317b27ba87
-- title:
--   Explicit Cost: in P grouping Input
-- statement:
--   The P of the input.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ExplicitCost/GroupingNumbers.lean#L40-L40
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/ExplicitCost/GroupingNumbers.lean#L40-L40

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_01.hex_c5.Def_ExplicitCost_GroupingDefs
import Definitions.hex_5c.hex_a0.Def_Printed_GroupingEntry
import Definitions.hex_83.hex_8b.Def_Eight_ViaGrouping_Search
import Mathlib.Tactic
import Definitions.hex_77.hex_fb.Def_ExplicitCost_GroupingNumbers
set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Eight Eight.SecNetworks Eight.ViaGrouping Paper QueryMachines Printed
variable (a b K : ℕ) {g : ℕ} (N : Net g) (P B : ℕ)

theorem ExplicitCost.inP_groupingInput : inP (groupingInput a b K N P B) = P := by sorry
