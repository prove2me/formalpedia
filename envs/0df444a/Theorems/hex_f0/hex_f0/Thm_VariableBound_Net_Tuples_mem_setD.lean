-- Prove2me | Theorems.hex_f0.hex_f0.Thm_VariableBound_Net_Tuples_mem_setD
-- name    : VariableBound.Net.Tuples.mem_setD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T00:19:26.176831+00:00
-- url     : https://prove2.me/theorems/f0f0e775-eb41-4bc1-86fb-27c6bebb6113
-- title:
--   Tuples: mem set D
-- statement:
--   A clause is in the set of a list of numbers iff its number is in the list.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Tuples.lean#L41-L42
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/variables/VariableBound/Net/Tuples.lean#L41-L42

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_84.hex_64.Def_VariableBound_Net_Defs
import Definitions.hex_23.hex_47.Def_VariableBound_Net_Basic
import Mathlib.Tactic.Convert
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Definitions.hex_08.hex_32.Def_VariableBound_Net_Tuples
set_option autoImplicit false
section
open VariableBound VariableBound.Net VariableBound.Net.Tuples
open Groundwork Groundwork.Prog Finset PaddedDescent.F VariableBound.Net.Basic
open PaddedDescent.F.Mark (Cl qv vio WfL occ)
open ClauseBound.ParityChecks (Vof)
variable {k n : ℕ} {D : Dat}

theorem VariableBound.Net.Tuples.mem_setD {m : ℕ} {l : List ℕ} {e : Fin m} : e ∈ Fld.setD m l ↔ e.val ∈ l := by sorry
