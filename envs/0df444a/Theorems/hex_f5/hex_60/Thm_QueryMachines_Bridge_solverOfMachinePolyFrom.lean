-- Prove2me | Theorems.hex_f5.hex_60.Thm_QueryMachines_Bridge_solverOfMachinePolyFrom
-- name    : QueryMachines.Bridge.solverOfMachinePolyFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T02:20:29.712215+00:00
-- url     : https://prove2.me/theorems/f56044dc-3ce5-4a27-883f-e09981cfa8ad
-- title:
--   Bridge: solver Of Machine Poly From
-- statement:
--   `SolverOfMachinePoly` follows from `RunForPoly`.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/SolverPoly.lean#L49-L73
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/rates/CountedToPadded/SolverPoly.lean#L49-L73

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_48.hex_f3.Def_CountedToPadded_Tables
import Definitions.hex_cf.hex_56.Def_ToTuring_Lib_Nat2
import Definitions.hex_5c.hex_1b.Def_ToTuring_Lib_Nat1b
import Definitions.hex_98.hex_48.Def_CountedToPadded_SolverPoly
set_option autoImplicit false
section
section
open QueryMachines QueryMachines.Bridge
open Groundwork Groundwork.PolyT PaddedDescent.F ClauseBound.Alg Printed Proof

theorem QueryMachines.Bridge.solverOfMachinePolyFrom : SolverOfMachinePolyFrom := by sorry
