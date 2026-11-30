-- Prove2me | Theorems.hex_f8.hex_b8.Thm_CountedRoute_onTheCountedRecursion
-- name    : CountedRoute.onTheCountedRecursion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T10:01:57.287422+00:00
-- url     : https://prove2.me/theorems/f8b8332e-ac17-45d1-a8f6-d4a11222d36a
-- title:
--   Counted Route: on The Counted Recursion
-- statement:
--   **The chain on the machine of Theorem A (b).**
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/CountedRoute/Main.lean#L89-L89
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/maintheorem/CountedRoute/Main.lean#L89-L89

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_e2.hex_dd.Def_CountedRoute_Defs
import Definitions.hex_e1.hex_57.Def_ThmVariables_PartA
import Definitions.hex_b7.hex_a4.Def_NamesInOrder_Main
import Definitions.hex_88.hex_9c.Def_MainRoute_GeneralMain
import Definitions.hex_a5.hex_b3.Def_CountedToPadded_Main
import Definitions.hex_db.hex_bb.Def_CountedToPadded_Need
import Definitions.hex_14.hex_dd.Def_CountedInstance_Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_06.hex_d4.Def_CountedRoute_Main
set_option autoImplicit false
section
section
open CountedRoute
open Turing Groundwork PaddedDescent.F ClauseBound.Alg QueryMachines QueryMachines.Bridge Printed CliqueLevels MainTheoremForms PairsToBound MainRoute NamesInOrder
open Sat3 (CNF)

theorem CountedRoute.onTheCountedRecursion : OnTheCountedRecursion := by sorry
