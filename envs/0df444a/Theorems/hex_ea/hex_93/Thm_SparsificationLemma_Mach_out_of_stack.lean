-- Prove2me | Theorems.hex_ea.hex_93.Thm_SparsificationLemma_Mach_out_of_stack
-- name    : SparsificationLemma.Mach.out_of_stack
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T04:01:49.428005+00:00
-- url     : https://prove2.me/theorems/ea939dc8-a88d-4de8-b3fd-5f526cc40138
-- title:
--   Mach: out of stack
-- statement:
--   What holds of all nodes that are ever on the stack holds of all results: a result was on the
--   stack one round before.
--
--   Source: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Mach/Walk.lean#L107-L124
-- source:
--   https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/proof/sparsification/SparsificationLemma/Mach/Walk.lean#L107-L124

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_fd.hex_4b.Def_SparsificationLemma_Mach_Defs
import Definitions.hex_3a.hex_bc.Def_ClauseBound_Alg_Top
import Definitions.hex_4f.hex_f8.Def_PaddedDescent_F_Top
import Definitions.hex_4f.hex_f8.Def_PaddedDescent_F_Top
import Definitions.hex_79.hex_93.Def_SparsificationLemma_Mach_Walk
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_a2.hex_01.Thm_WidthK_InvK_step
attribute [local fun_prop] Groundwork.PolyT.all


set_option autoImplicit false
section
section
open SparsificationLemma SparsificationLemma.Mach
open Groundwork Groundwork.Prog Groundwork.Sparsify CountKSat CountKSatRate UniformInK PaddedDescent PaddedDescent.F ClauseBound.Alg
variable {σ : Type} (step : σ → Option (σ × σ))

theorem SparsificationLemma.Mach.out_of_stack (P : σ → Prop) (s : σ) (h : ∀ i, ∀ x ∈ ((round step)^[i] ([s], [])).1, P x) (i : ℕ) :
    ∀ x ∈ ((round step)^[i] ([s], [])).2, P x := by sorry
