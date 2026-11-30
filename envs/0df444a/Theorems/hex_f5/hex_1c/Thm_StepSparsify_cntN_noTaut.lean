-- Prove2me | Theorems.hex_f5.hex_1c.Thm_StepSparsify_cntN_noTaut
-- name    : StepSparsify.cntN_noTaut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T03:52:41.008921+00:00
-- url     : https://prove2.me/theorems/f51c21c8-1340-4a01-b2ba-9d243ae63fce
-- title:
--   Step Sparsify: cnt N no Taut
-- statement:
--   Deleting the clauses that contain a variable together with its negation does not change the
--   number of satisfying assignments.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/StepSparsify/WalkCount.lean#L38-L43
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/StepSparsify/WalkCount.lean#L38-L43

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_15.hex_ac.Def_StepSparsify_Defs
import Definitions.hex_26.hex_32.Def_StepSparsify_Walk
import Definitions.hex_3b.hex_ad.Def_SparsificationLemma_One
import Definitions.hex_61.hex_1f.Def_UniformInK_Tree_Stack
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_28.hex_78.Def_CountKSatRate_Top
import Definitions.hex_28.hex_78.Def_CountKSatRate_Top
import Definitions.hex_32.hex_c1.Def_CountKSat_Top_Count
import Definitions.hex_32.hex_c1.Def_CountKSat_Top_Count
import Definitions.hex_ec.hex_26.Def_StepSparsify_WalkCount
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open StepSparsify
open Finset Groundwork Groundwork.Prog CountKSat PaddedDescent PaddedDescent.F CountKSatRate CountKSatRate.Top ClauseBound.TopN UniformInK SparsificationLemma
open Groundwork.Sparsify (PFml leaves round)

theorem StepSparsify.cntN_noTaut (n : ℕ) (ψ : PFml) : cntN n (noTaut ψ) = cntN n ψ := by sorry
