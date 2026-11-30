-- Prove2me | Theorems.hex_f9.hex_f3.Thm_CircuitLowerBound_Oracle_stk_inl
-- name    : CircuitLowerBound.Oracle.stk_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T17:57:45.071681+00:00
-- url     : https://prove2.me/theorems/f9f38a92-1344-4f4f-af7e-b481065ee61e
-- title:
--   Oracle: stk inl
-- statement:
--   The Oracle construction uses the stk inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Oracle/Machine.lean#L164-L164
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/consequences/CircuitLowerBound/Oracle/Machine.lean#L164-L164

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_bb.hex_c5.Def_CircuitLowerBound_InterfacesPolyT
import Definitions.hex_b6.hex_b8.Def_ToTuring_TM_Run
import Mathlib.Tactic
import Definitions.hex_09.hex_25.Def_CircuitLowerBound_Oracle_Machine
set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Oracle
open ENP Turing Groundwork.TM
variable (M : TM2ComputableAux Bool Bool)
variable {M}

theorem CircuitLowerBound.Oracle.stk_inl (T : ∀ k, List (M.tm.Γ k)) (n : NS → List Bool) (k : M.tm.K) : stk M T n (.inl k) = T k := by sorry

attribute [defeq] CircuitLowerBound.Oracle.stk_inl
